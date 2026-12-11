"""Record or replay the factor proposals for the 41-site certificate."""

import argparse
import gzip
import time

import numpy as np

from cut_certificate import CertifiedChain, SCALE, certify


MAGIC = b"PC-3062 short factors 1\n"
ESCAPE = -(1 << 31)


def read_exact(stream, size):
    data = stream.read(size)
    if len(data) != size:
        raise ValueError("Truncated factor witness")
    return data


def write_matrix(stream, values):
    flat = values.ravel()
    outside = (flat <= ESCAPE) | (flat > -ESCAPE - 1)
    words = flat.astype("<i4")
    words[outside] = ESCAPE
    stream.write(words.tobytes())
    stream.write(flat[outside].astype("<i8", copy=False).tobytes())


def read_matrix(stream, rows, cols):
    flat = np.frombuffer(read_exact(stream, 4 * rows * cols), dtype="<i4").astype(np.int64)
    outside = flat == ESCAPE
    count = int(np.count_nonzero(outside))
    if count:
        flat[outside] = np.frombuffer(read_exact(stream, 8 * count), dtype="<i8")
    if int(flat.min()) < -2 * SCALE or int(flat.max()) > 2 * SCALE:
        raise ValueError("Factor entry exceeds the certificate's integer range")
    return flat.reshape(rows, cols)


class RecordFactors(CertifiedChain):
    def __init__(self, bond, time_step, length, stream):
        super().__init__(bond, time_step, length)
        self.stream = stream

    def propose_qr(self, matrix):
        basis, transfer = super().propose_qr(matrix)
        write_matrix(self.stream, basis)
        write_matrix(self.stream, transfer)
        return basis, transfer

    def propose_split(self, matrix):
        basis, transfer = super().propose_split(matrix)
        self.stream.write(bytes([basis.shape[1]]))
        write_matrix(self.stream, basis)
        write_matrix(self.stream, transfer)
        return basis, transfer


class ReplayFactors(CertifiedChain):
    def __init__(self, bond, time_step, length, stream):
        super().__init__(bond, time_step, length)
        self.stream = stream

    def propose_qr(self, matrix):
        rows, cols = matrix.shape
        rank = min(rows, cols)
        return read_matrix(self.stream, rows, rank), read_matrix(self.stream, rank, cols)

    def propose_split(self, matrix):
        rows, cols = matrix.shape
        rank = read_exact(self.stream, 1)[0]
        if not 1 <= rank <= min(self.bond, rows, cols):
            raise ValueError("Invalid rank in factor witness")
        return read_matrix(self.stream, rows, rank), read_matrix(self.stream, rank, cols)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("record", "replay"))
    parser.add_argument("file")
    args = parser.parse_args()
    start = time.perf_counter()
    if args.mode == "record":
        with gzip.open(args.file, "xb", compresslevel=1) as stream:
            stream.write(MAGIC)
            certify(14, 302, short=True,
                    chain_factory=lambda bond, step, length: RecordFactors(bond, step, length, stream))
    else:
        with gzip.open(args.file, "rb") as stream:
            if read_exact(stream, len(MAGIC)) != MAGIC:
                raise ValueError("Unrecognized factor witness")
            certify(14, 302, short=True,
                    chain_factory=lambda bond, step, length: ReplayFactors(bond, step, length, stream))
            if stream.read(1):
                raise ValueError("Unexpected data after the final proposal")
    print(f"{args.mode} wall time: {time.perf_counter() - start:.2f}s")


if __name__ == "__main__":
    main()
