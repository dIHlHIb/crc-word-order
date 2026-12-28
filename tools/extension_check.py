"""Independent checks for the detection result and the reordering/lane extension.

1. Swap detection, four 24-bit lanes: for every one of the 32,768 degree-16
   generators the CRC nullity on each lane pair is computed twice, by rank of
   the actual CRC columns and by the gcd formula; the lane-local width is
   their maximum (at least 2). For 0x10117 both tags are run on frames whose
   swap the CRC misses.
2. Any reordering, linear tags: the CRC rank on the 72-dimensional zero-sum
   space and full joint rank with the second CRC x^57 + x + 1.
3. The one-swap label tables for 3 to 8 lanes, decoded independently of the
   program that produced them.
"""
import csv
import random
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
W = 24


def mod(a, g):
    while a.bit_length() >= g.bit_length():
        a ^= g << (a.bit_length() - g.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, mod(a, b)
    return a


def crc(frame, g):
    message = 0
    for word in frame:
        message = message << W | word
    return mod(message << (g.bit_length() - 1), g)


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            top = v.bit_length()
            if top not in pivots:
                pivots[top] = v
                break
            v ^= pivots[top]
    return len(pivots)


def powers(g, count):
    r = g.bit_length() - 1
    out, x = [], 1 << r            # augmented: x^r times the message
    for _ in range(count):
        out.append(mod(x, g))
        x = mod(x << 1, g)
    return out


def pair_nullity(g, n=4):
    p = powers(g, n*W)
    def column(i, j, b):          # word bit b set in lanes i and j (lane 0 most significant)
        return p[(n-1-i)*W + b] ^ p[(n-1-j)*W + b]
    return {(i, j): W - rank(column(i, j, b) for b in range(W)) for i, j in combinations(range(n), 2)}


def detection_census():
    hist = Counter()
    for g in range(0x10001, 0x20000, 2):
        null = pair_nullity(g)
        formula = {d: W - 16 + gcd(g, 1 << (W*d) | 1).bit_length() - 1 for d in (1, 2, 3)}
        assert all(null[i, j] == formula[j - i] for i, j in null), hex(g)
        hist[max(2, *null.values())] += 1
    return hist


def rank_tag(frame):
    """Two bits: sum of lane label times frame rank in GF(4)."""
    gf4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    tag = 0
    for lane, word in enumerate(frame):
        tag ^= gf4[lane][sum(v < word for v in frame)]
    return tag


def gf512(a, b, poly=0b1000010001):     # x^9 + x^4 + 1, irreducible
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> 9:
            a ^= poly
    return out


def local_tag(frame):
    """Nine bits: XOR over lanes of (lane label) * (low nine bits)."""
    tag = 0
    for lane, word in enumerate(frame):
        tag ^= gf512(lane, word & 511)
    return tag


def detection_example():
    g = 0x10117
    assert gcd(0x1ff, 0b1000010001) == 1 and all(gf512(a, b) for a in range(1, 512) for b in (1, 2, 3))
    # Words whose exchange between lanes i, j the CRC misses: a nullspace of 9 dims.
    rng = random.Random(1224)
    p = powers(g, 4*W)
    tested = 0
    for i, j in combinations(range(4), 2):
        cols = [p[(3-i)*W + b] ^ p[(3-j)*W + b] for b in range(W)]
        # Solve for the kernel by elimination over (column, word) pairs.
        rows, basis = {}, []
        for b, c in enumerate(cols):
            word = 1 << b
            while c and c.bit_length() in rows:
                c2, w2 = rows[c.bit_length()]
                c ^= c2
                word ^= w2
            if c:
                rows[c.bit_length()] = (c, word)
            else:
                basis.append(word)
        assert len(basis) == 9
        span = {0}
        for v in basis:
            span |= {s ^ v for s in span}
        assert len({u & 511 for u in span}) == 512        # low 9 bits injective
        for delta in span - {0}:
            frame = [rng.getrandbits(W) for _ in range(4)]
            frame[j] = frame[i] ^ delta
            moved = list(frame)
            moved[i], moved[j] = moved[j], moved[i]
            assert crc(frame, g) == crc(moved, g) and frame != moved
            assert rank_tag(frame) != rank_tag(moved) and local_tag(frame) != local_tag(moved)
            tested += 1
    # Rank tag with repeated values: every frame over a 4-letter alphabet.
    for frame in product(range(4), repeat=4):
        for i, j in combinations(range(4), 2):
            if frame[i] != frame[j]:
                moved = list(frame)
                moved[i], moved[j] = moved[j], moved[i]
                assert rank_tag(frame) != rank_tag(moved)
    # A clique of four frames: the generator itself in one lane.
    clique = [tuple(g if k == m else 0 for k in range(4)) for m in range(4)]
    assert len({crc(f, g) for f in clique}) == 1
    return tested


def reorder_linear():
    g, h = 0x10117, (1 << 57) | 0b11
    pg, ph = powers(g, 4*W), powers(h, 4*W)
    # Zero-sum differences: word bit b in lanes i and i+1.
    vecs = [(i, b) for i in range(3) for b in range(W)]
    old = [pg[(3-i)*W + b] ^ pg[(2-i)*W + b] for i, b in vecs]
    joint = [(ph[(3-i)*W + b] ^ ph[(2-i)*W + b]) << 16 | o for (i, b), o in zip(vecs, old)]
    assert gcd(g, 1 << W | 1) == 0b11
    return rank(old), rank(joint)


def ball(word):
    yield word
    for i, j in combinations(range(len(word)), 2):
        if word[i] != word[j]:
            other = list(word)
            other[i], other[j] = other[j], other[i]
            yield tuple(other)


def lane_tables():
    summary = {}
    with (ROOT / "extension" / "lanes.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            shape = [int(c) for c in row["multiplicities"]]
            n = int(row["lanes"])
            assert sum(shape) == n and shape == sorted(shape, reverse=True)
            symbols = [s for s, m in enumerate(shape) for _ in range(m)]
            orders = sorted(set(permutations(symbols)))
            colours = bytes.fromhex(row["colors_lex_hex"])
            assert len(orders) == len(colours) == int(row["vertices"])
            colour = dict(zip(orders, colours))
            assert len(set(colours)) == int(row["labels"]) == max(colours) + 1
            for observed in orders:
                tags = [colour[source] for source in ball(observed)]
                assert len(tags) == len(set(tags)), (row["multiplicities"], observed)
            low, high = summary.get(n, (n*(n-1), 0))
            summary[n] = (low, max(high, int(row["labels"])))
    def parts(k, top):
        if k == 0:
            yield ()
        for first in range(min(k, top), 0, -1):
            for rest in parts(k - first, first):
                yield (first, *rest)
    with (ROOT / "extension" / "lanes.csv").open(newline="") as stream:
        seen = sorted(tuple(map(int, r["multiplicities"])) for r in csv.DictReader(stream))
    assert seen == sorted(s for n in range(3, 9) for s in parts(n, n)), "missing or repeated shape"
    return summary


def lane_lower_bound(n, g=0x10117):
    """n(n-1) frames: n-2 zeros, g and x*g. All have CRC 0 and any two share an
    observation after at most one swap each."""
    frames = [tuple(g if k == a else (g << 1) if k == b else 0 for k in range(n))
              for a in range(n) for b in range(n) if a != b]
    assert all(mod(f[k], g) == 0 for f in frames for k in range(n))
    for u, v in combinations(frames, 2):
        assert set(ball(u)) & set(ball(v))
    return len(frames)


def main():
    hist = detection_census()
    print("Lane-local XOR width -> generator count (four 24-bit lanes):", dict(sorted(hist.items())))
    print(f"0x10117: lane nullities {sorted(set(pair_nullity(0x10117).values()))}; "
          f"2-bit rank tag and 9-bit local tag caught {detection_example():,} CRC-invisible swaps")
    old, joint = reorder_linear()
    print(f"Any reordering, 0x10117: CRC rank {old} on the 72-dim zero-sum space -> "
          f"{72 - old} linear bits needed; with x^57+x+1 joint rank {joint}")
    assert (old, joint) == (15, 72)
    table = lane_tables()
    for n, (low, high) in sorted(table.items()):
        assert lane_lower_bound(n) == low
        print(f"{n} lanes, one swap: {low} <= labels <= {high}; "
              f"bits {(low-1).bit_length()}..{(high-1).bit_length()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require assertions. Disable Python optimization.")
    main()
