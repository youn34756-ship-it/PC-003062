"""Check a finite PXP cut with dyadic matrix-product arithmetic.

QR and SVD propose factors. All factor residuals, Gram errors, and
observable bounds are checked using integer operations.
"""

import argparse
import math
from fractions import Fraction

import numpy as np


SCALE = 1 << 31
GRAM_LIMIT = SCALE >> 17
H = Fraction(1, 128)
LENGTH = 73
FIRST = 568
LAST = 805


def ceil_root(value):
    root = math.isqrt(value)
    return root + (root * root != value)


def ceiling_norm(matrix):
    maximum = int(np.max(np.abs(matrix)))
    if maximum * maximum * matrix.size < 1 << 63:
        square = int(np.square(matrix).sum())
    else:
        square = sum(int(entry) ** 2 for entry in matrix.flat)
    return ceil_root(square)


def rounded_proposal(matrix):
    if not np.all(np.isfinite(matrix)) or float(np.max(np.abs(matrix))) > 2:
        raise ArithmeticError("factor proposal is outside the permitted range")
    return np.rint(matrix * SCALE).astype(np.int64)


def product(left, right):
    """Return the rounded product and a Frobenius error bound in dyadic units."""
    # With both operand vector norms at most 5/4, every exact dot product
    # has absolute partial sums at most (25/16) * SCALE^2 < 2^63.
    for matrix, axis in ((left, 1), (right, 0)):
        if int(np.max(np.abs(matrix))) > 2 * SCALE or matrix.shape[axis] > 256:
            raise ArithmeticError("integer product operand out of range")
        rounded_above = (np.abs(matrix) + 1023) >> 10
        if np.any(np.square(rounded_above).sum(axis=axis) > (5 * (SCALE >> 12)) ** 2):
            raise ArithmeticError("integer product norm too large")
    raw = left @ right
    result = (raw + SCALE // 2) // SCALE
    return result, (ceil_root(result.size) + 1) // 2


def verified_factor(matrix, basis, transfer):
    reconstructed, rounding = product(basis, transfer)
    gram, gram_rounding = product(basis.T, basis)
    identity = SCALE * np.eye(gram.shape[0], dtype=np.int64)
    if ceiling_norm(gram - identity) + gram_rounding > GRAM_LIMIT:
        raise ArithmeticError("canonical tensor is not sufficiently isometric")
    return ceiling_norm(reconstructed - matrix) + rounding


def rotation(time):
    """Enclose the exact sine and cosine by alternating rational series."""
    entries = []
    for order in (0, 1):
        low = sum(
            (-1) ** n * time ** (2 * n + order) / math.factorial(2 * n + order)
            for n in range(8)
        )
        high = low + time ** (16 + order) / math.factorial(16 + order)
        rounded = round((low + high) * SCALE / 2)
        if max(abs(low * SCALE - rounded), abs(high * SCALE - rounded)) > 1:
            raise ArithmeticError("rotation coefficient enclosure failed")
        entries.append(rounded)
    cosine, sine = entries
    return np.array([[cosine, sine], [-sine, cosine]], dtype=np.int64)


class CertifiedChain:
    def __init__(self, bond, time_step=H, length=LENGTH):
        self.length = length
        self.tensors = [
            SCALE * np.array([[[0], [1]]] if (site - length // 2) % 2 == 0 else [[[1], [0]]],
                             dtype=np.int64)
            for site in range(length)
        ]
        self.center = 0
        self.bond = bond
        self.error_units = 0
        self.time_step = time_step
        self.half_rotation = rotation(time_step / 2)
        self.full_rotation = rotation(time_step)

    def add_error(self, units):
        # All unchanged canonical environments have joint operator norm below 1.01.
        self.error_units += (101 * units + 99) // 100

    def propose_qr(self, matrix):
        basis, transfer = np.linalg.qr(matrix / SCALE)
        return rounded_proposal(basis), rounded_proposal(transfer)

    def position(self, target):
        while self.center != target:
            index = self.center
            tensor = self.tensors[index]
            left, _, right = tensor.shape
            move_right = index < target
            matrix = tensor.reshape(left * 2, right) if move_right else tensor.reshape(left, 2 * right).T
            basis, transfer = self.propose_qr(matrix)
            residual = verified_factor(matrix, basis, transfer)
            if move_right:
                neighbor = self.tensors[index + 1]
                absorbed, rounding = product(transfer, neighbor.reshape(right, -1))
                self.tensors[index] = basis.reshape(left, 2, -1)
                self.tensors[index + 1] = absorbed.reshape(basis.shape[1], 2, -1)
                self.center += 1
            else:
                neighbor = self.tensors[index - 1]
                absorbed, rounding = product(neighbor.reshape(-1, left), transfer.T)
                self.tensors[index] = basis.T.reshape(-1, 2, right)
                self.tensors[index - 1] = absorbed.reshape(-1, 2, basis.shape[1])
                self.center -= 1
            self.add_error(residual + rounding)

    def propose_split(self, matrix):
        basis, singular_values, right = np.linalg.svd(matrix / SCALE, full_matrices=False)
        rank = min(self.bond, max(1, int(np.count_nonzero(singular_values > 1 / SCALE))))
        q = rounded_proposal(basis[:, :rank])
        tail = rounded_proposal(singular_values[:rank, None] * right[:rank, :])
        return q, tail

    def split(self, matrix):
        q, tail = self.propose_split(matrix)
        return q, tail, verified_factor(matrix, q, tail)

    def gate(self, site, gate):
        start = site - 1
        self.position(start)
        left, middle, right = self.tensors[start:site + 2]
        a, _, x = left.shape
        y, _, b = right.shape
        pair, pair_error = product(left.reshape(a * 2, x), middle.reshape(x, 2 * y))
        block, block_error = product(pair.reshape(4 * a, y), right.reshape(y, 2 * b))
        block = block.reshape(a, 2, 2, 2, b)
        # Bound the Frobenius norm by two when applying the approximate rotation.
        clipped = (np.abs(block) + 1023) >> 10
        if int(np.square(clipped).sum()) > (2 * (SCALE >> 10)) ** 2:
            raise ArithmeticError("three-site center norm too large")
        values = block[:, 0, :, 0, :].transpose(0, 2, 1).reshape(-1, 2)
        rotated, rotation_error = product(values, gate)
        block[:, 0, :, 0, :] = rotated.reshape(a, b, 2).transpose(0, 2, 1)
        # Each entry error of the two by two rotation is at most one unit.
        rotation_approximation = 4
        q_left, rest, first_split = self.split(block.reshape(a * 2, 4 * b))
        q_right, rest, second_split = self.split(rest.reshape(-1, 2 * b))
        self.tensors[start] = q_left.reshape(a, 2, -1)
        self.tensors[site] = q_right.reshape(-1, 2, q_right.shape[1])
        self.tensors[site + 1] = rest.reshape(-1, 2, b)
        self.center = site + 1
        self.add_error(pair_error + block_error + rotation_error + rotation_approximation
                       + first_split + second_split)

    def reflect(self):
        self.tensors = [tensor.transpose(2, 1, 0) for tensor in reversed(self.tensors)]
        self.center = self.length - 1 - self.center

    def sweep(self, first, rotation_matrix):
        # Same-parity gates commute. The odd-length cut keeps their parity
        # under reflection, so start each sweep near the canonical center.
        reverse = self.center > self.length // 2
        if reverse:
            self.reflect()
        for site in range(first, self.length - 1, 2):
            self.gate(site, rotation_matrix)
        if reverse:
            self.reflect()

    def step(self):
        self.sweep(2, self.half_rotation)
        self.sweep(1, self.full_rotation)
        self.sweep(2, self.half_rotation)

    def lower_bound(self, step):
        self.position(self.length // 2)
        empty = self.tensors[self.center][:, 0, :]
        square = sum(int(entry) ** 2 for entry in empty.flat)
        # The canonical environments also have least singular value above 0.99.
        amplitude = Fraction(99 * math.isqrt(square), 100 * SCALE)
        splitting = step * (self.length - 3) * self.time_step ** 3
        amplitude = amplitude - Fraction(self.error_units, SCALE) - splitting
        return max(Fraction(0), amplitude) ** 2


def certify(bond, steps, coarse=False, *, short=False, chain_factory=CertifiedChain):
    if short:
        length, time_step, first, last, threshold = 41, Fraction(1, 48), 213, 302, Fraction(1, 30)
    elif coarse:
        length, time_step, first, last, threshold = LENGTH, 2 * H, 284, 403, Fraction(1, 32)
    else:
        length, time_step, first, last, threshold = LENGTH, H, FIRST, LAST, Fraction(1, 25)
    chain = chain_factory(bond, time_step, length)
    minimum = None
    prefix_end = min(first, steps) if short else 0
    if prefix_end:
        chain.sweep(2, chain.half_rotation)
    for index in range(1, steps + 1):
        if index <= prefix_end:
            # Fuse adjacent even half steps up to the first sampled state.
            chain.sweep(1, chain.full_rotation)
            chain.sweep(2, chain.half_rotation if index == prefix_end else chain.full_rotation)
        else:
            chain.step()
        if index >= first:
            bound = chain.lower_bound(index)
            if minimum is None or bound < minimum:
                minimum = bound
        if index % 50 == 0:
            print(f"{index}/{steps} matrix-product error <= {chain.error_units / SCALE:.8f}",
                  flush=True)
    if steps != last:
        print(f"Arithmetic pilot finished at t={float(steps * time_step):.6f}.")
        return
    assert minimum is not None
    crossings = length // 2 + 1
    if short:
        boundary = 4 * (LAST * H) ** crossings / math.factorial(crossings)
    else:
        boundary = 2 * (2 * last * time_step) ** crossings / math.factorial(crossings)
    rigorous_defect = minimum - time_step / 2 - boundary
    print(f"center defect lower bound at grid points >= {float(minimum):.8f}")
    if minimum < threshold:
        raise ArithmeticError("the grid bound required by the Lean reduction was not certified")
    print(f"Exact grid lower bound is at least {threshold}.")
    print(f"boundary error <= {float(boundary):.8f}")
    print(f"ring defect lower bound on the full interval >= {float(rigorous_defect):.8f}")
    if rigorous_defect <= Fraction(1, 100):
        raise ArithmeticError("positive defect with the required margin was not certified")
    print(f"Exact lower bound exceeds 1/100.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bond", type=int)
    grids = parser.add_mutually_exclusive_group()
    grids.add_argument("--coarse", action="store_true", help="use the 73-site cut and 1/64 grid")
    grids.add_argument("--short", action="store_true", help="use the 41-site cut and 1/48 grid")
    parser.add_argument("--steps", type=int)
    args = parser.parse_args()
    last_step = 302 if args.short else ((LAST + 1) // 2 if args.coarse else LAST)
    steps = last_step if args.steps is None else args.steps
    bond = (14 if args.short else 16) if args.bond is None else args.bond
    if not 1 <= bond <= 32 or not 1 <= steps <= last_step:
        parser.error(f"use 1 to 32 bond dimensions and 1 to {last_step} steps")
    certify(bond, steps, args.coarse, short=args.short)
