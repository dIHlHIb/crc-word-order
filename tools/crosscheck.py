"""Cross-check the two-edge derivation against actual permutations and bit-serial CRCs."""
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IDENTITY = (0, 1, 2, 3)


def swap(order, i, j):
    out = list(order)
    out[i], out[j] = out[j], out[i]
    return tuple(out)


def operations():
    one = {IDENTITY, *(swap(IDENTITY, i, j) for i, j in combinations(range(4), 2))}
    return sorted({tuple(p[i] for i in q) for p in one for q in one} - {IDENTITY})


def serial(message, generator):
    width = generator.bit_length() - 1
    high = 1 << (width - 1)
    mask = (1 << width) - 1
    taps = generator & mask
    state = 0
    for bit in range(95, -1, -1):
        feedback = bool(state & high) ^ bool(message & (1 << bit))
        state = (state << 1) & mask
        if feedback:
            state ^= taps
    return state


def rank(columns):
    # Eliminate across the column list in increasing output-bit order.
    rows = list(columns)
    count = 0
    for bit in range(max(rows, default=0).bit_length()):
        pivot = next((i for i in range(count, len(rows)) if rows[i] & (1 << bit)), None)
        if pivot is None:
            continue
        rows[pivot], rows[count] = rows[count], rows[pivot]
        for i in range(count+1, len(rows)):
            if rows[i] & (1 << bit):
                rows[i] ^= rows[count]
        count += 1
    return count


def check(g, h, old_minimum, perms):
    old = [serial(1 << i, g) for i in range(96)]
    extra = [serial(1 << i, h) for i in range(96)]
    ranks = []
    for p in perms:
        raw, crc, joint = [], [], []
        for lane in IDENTITY:
            for bit in range(24):
                i = (3 - lane)*24 + bit
                j = (3 - p[lane])*24 + bit
                raw.append((1 << i) ^ (1 << j))
                orig = old[i] ^ old[j]
                crc.append(orig)
                joint.append(((extra[i] ^ extra[j]) << 16) | orig)
        dimension = rank(raw)
        if rank(joint) != dimension:
            raise ValueError(f"blind difference for {g:#x}, {h:#x}, {p}")
        if dimension == 48:
            ranks.append(rank(crc))
    if min(ranks) != old_minimum:
        raise ValueError(f"wrong original rank for {g:#x}")


def odd_monic_polynomials(degree):
    if degree < 0:
        return 0
    return 1 if degree == 0 else 1 << (degree-1)


def width_distribution():
    # g=(x+1)^a (x²+x+1)^b u. Inclusion-exclusion counts u coprime to both.
    counts = Counter()
    for a in range(17):
        for b in range(1 + (16-a)//2):
            m = 16 - a - 2*b
            count = (odd_monic_polynomials(m) - odd_monic_polynomials(m-1)
                     - odd_monic_polynomials(m-2) + odd_monic_polynomials(m-3))
            if count:
                counts[32+a+2*b] += count
    return counts


def main():
    with (ROOT / "certificates/crc16-w24.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    widths = Counter(int(row["linear_lower_bits"]) for row in rows)
    if widths != width_distribution():
        raise ValueError("table histogram disagrees with independent factor count")
    first = {}
    for row in rows:
        first.setdefault(int(row["linear_lower_bits"]), int(row["generator"], 16))
    selected = set(first.values()) | {0x10117, 0x11021, 0x18005, 0x1002d}
    perms = operations()
    if len(perms) != 17:
        raise ValueError("unexpected number of relative permutations")
    for row in rows:
        g = int(row["generator"], 16)
        if g in selected:
            check(g, int(row["additional_crc"], 16), int(row["min_existing_rank"]), perms)
    print(f"Bit-serial CRC and all {len(perms)} relative permutations agree for {len(selected)} original generators.")
    print(f"Independent factor count matches all {len(widths)} occupied widths.")


if __name__ == "__main__":
    main()
