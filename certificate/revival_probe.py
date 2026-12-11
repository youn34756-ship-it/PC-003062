"""Find a candidate local observable to certify in the bare PXP chain."""

import argparse
import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply


def blockaded_words(length):
    words = [0]
    for site in range(length):
        bit = 1 << site
        words += [word | bit for word in words if not word & (bit >> 1)]
    return [word for word in words if not (word & 1 and word & (1 << (length - 1)))]


def defect_curve(length, count):
    words = blockaded_words(length)
    indices = {word: index for index, word in enumerate(words)}
    rows = []
    columns = []
    for column, word in enumerate(words):
        for site in range(length):
            neighbors = (1 << ((site - 1) % length)) | (1 << ((site + 1) % length))
            if not word & neighbors:
                rows.append(indices[word ^ (1 << site)])
                columns.append(column)
    size = len(words)
    generator = coo_matrix(
        (-1j * np.ones(len(rows)), (rows, columns)), shape=(size, size)
    ).tocsr()
    neel = sum(1 << site for site in range(0, length, 2))
    initial = np.zeros(size, dtype=complex)
    initial[indices[neel]] = 1
    # Site zero starts occupied. Its empty-site probability is zero at a revival.
    empty = np.array([not word & 1 for word in words])
    start = math.sqrt(2) * math.pi
    stop = 2 * math.pi
    states = expm_multiply(
        generator, initial, start=start, stop=stop, num=count, traceA=0
    )
    defects = np.sum(np.abs(states[:, empty]) ** 2, axis=1)
    return np.linspace(start, stop, count), defects


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", type=int, nargs="+")
    parser.add_argument("--samples", type=int, default=81)
    args = parser.parse_args()
    if args.samples < 2 or any(length < 4 or length % 2 for length in args.lengths):
        parser.error("lengths must be even and at least four, with at least two samples")
    for length in args.lengths:
        times, defects = defect_curve(length, args.samples)
        index = int(np.argmin(defects))
        print(f"L={length}: smallest sampled defect={defects[index]:.8f}, t={times[index]:.8f}")


if __name__ == "__main__":
    main()
