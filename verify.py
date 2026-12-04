"""Verify the fixed-CRC certificates with polynomial arithmetic over GF(2)."""
import argparse
import csv
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LANES = tuple(range(4))
PAIRS = tuple(combinations(LANES, 2))
SPACES = [((i, j), (i, k)) for i, j, k in combinations(LANES, 3)]
SPACES += [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
FIELDS = ["generator", "min_existing_rank", "linear_lower_bits", "additional_crc", "attempts"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def divmod2(value, divisor):
    quotient = 0
    while value and value.bit_length() >= divisor.bit_length():
        shift = value.bit_length() - divisor.bit_length()
        quotient |= 1 << shift
        value ^= divisor << shift
    return quotient, value


def gcd(a, b):
    while b:
        a, b = b, divmod2(a, b)[1]
    return a


def multiply(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            index = value.bit_length()
            if index not in pivots:
                pivots[index] = value
                break
            value ^= pivots[index]
    return len(pivots)


def check_witness(g, h, width):
    lower = 32 + gcd(g, (1 << 48) | 1).bit_length() - 1
    require(h > 0 and lower == width == h.bit_length() - 1 and h & 1, f"{g:#x}: bad degree or polynomial")
    lcm = multiply(g, divmod2(h, gcd(g, h))[0])
    # Rem(M, lcm) has the same zero set as the pair (rem(M,g), rem(M,h)).
    powers = [1]
    for _ in range(95):
        value = powers[-1] << 1
        if value.bit_length() == lcm.bit_length():
            value ^= lcm
        powers.append(value)
    columns = {(i, j): [powers[24 * (3-i) + bit] ^ powers[24 * (3-j) + bit]
                        for bit in range(24)] for i, j in PAIRS}
    for a, b in SPACES:
        require(rank(columns[a] + columns[b]) == 48, f"{g:#x}: blind difference for {h:#x} in {a},{b}")


def verify_table(path):
    hist = Counter()
    with path.open(newline="") as stream:
        rows = csv.DictReader(stream)
        require(rows.fieldnames == FIELDS, "unexpected CSV header")
        for g, row in zip(range(0x10001, 0x20000, 2), rows, strict=True):
            require(None not in row and all(row.values()), f"{g:#x}: malformed CSV row")
            require(int(row["generator"], 16) == g, "missing, repeated or out-of-order generator")
            width = int(row["linear_lower_bits"])
            require(int(row["min_existing_rank"]) == 48-width, f"{g:#x}: bad old rank")
            require(int(row["attempts"]) >= 1, f"{g:#x}: invalid search counter")
            check_witness(g, int(row["additional_crc"], 16), width)
            hist[width] += 1
    return hist


def tag(word):
    """Twelve symbols, shared across multisets."""
    orders = sorted(set(permutations(word)))
    if len(orders) < 24:
        return orders.index(word)
    even = [order for order in orders if sum(order[i] > order[j] for i, j in PAIRS) % 2 == 0]
    representative = word if word in even else word[-1:] + word[:-1]
    return even.index(representative)


def ball(word):
    yield word
    for i, j in PAIRS:
        if word[i] != word[j]:
            other = list(word)
            other[i], other[j] = other[j], other[i]
            yield tuple(other)


def check_tags():
    for observed in product(LANES, repeat=4):
        sources = list(ball(observed))
        labels = [tag(word) for word in sources]
        require(len(set(labels)) == len(sources) and max(labels) < 12, f"ambiguous tags at {observed}")
    clique = set(permutations((0, 0, 0x10117, 0x2022e)))
    require(len(clique) == 12, "lower-bound clique size")
    for u, v in combinations(clique, 2):
        require(set(ball(u)).intersection(ball(v)), "disjoint balls in lower-bound clique")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=ROOT / "certificates" / "crc16-w24.csv")
    args = parser.parse_args()
    check_tags()
    hist = verify_table(args.table)
    print(f"{sum(hist.values()):,} generators, {len(SPACES)*sum(hist.values()):,} full-rank restrictions")
    print("Additional bits -> generator count:", dict(sorted(hist.items())))
    print("12-label codec verified for all four-lane order and equality patterns")


if __name__ == "__main__":
    main()
