"""Exhaustive small cases for the detection and reordering theorems.

For each selected case, enumerate the frames and compute CRCs by bitwise
long division. Search for detecting tags and measure the dimension of the
CRC-invisible differences for arbitrary reordering.
"""
from itertools import combinations, permutations, product


def mod(a, g):
    while a.bit_length() >= g.bit_length():
        a ^= g << (a.bit_length() - g.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, mod(a, b)
    return a


def crc(frame, w, g):
    message = 0
    for word in frame:
        message = message << w | word
    return mod(message << (g.bit_length() - 1), g)


def swapped(frame, i, j):
    out = list(frame)
    out[i], out[j] = out[j], out[i]
    return tuple(out)


def excess(g, w, d):
    return gcd(g, 1 << (w*d) | 1).bit_length() - 1


def flat(frame, w):
    value = 0
    for word in frame:
        value = value << w | word
    return value


def linear_width(blind, bits):
    """Least k such that some k x bits binary matrix kills no blind vector.

    Branch on rows covering a chosen uncovered vector. A set of rows
    works when every blind vector has odd overlap with some row.
    """
    blind = sorted(blind)
    if not blind:
        return 0
    masks = []
    for row in range(1, 1 << bits):
        masks.append(sum(1 << i for i, v in enumerate(blind) if (row & v).bit_count() & 1))
    masks = sorted(set(masks), key=lambda m: -m.bit_count())
    best = masks[0].bit_count()

    def search(todo, k):
        if not todo:
            return True
        if k == 0 or todo.bit_count() > k*best:
            return False
        low = todo & -todo
        return any(search(todo & ~m, k-1) for m in masks if m & low)

    k = 1
    while not search((1 << len(blind)) - 1, k):
        k += 1
    return k


def subspace_dimension(vectors):
    """Dimension of a set known to be a subspace minus zero; checks closure."""
    vectors = set(vectors)
    assert all(a ^ b in vectors or a == b for a in vectors for b in vectors), "not a subspace"
    k = (len(vectors) + 1).bit_length() - 1
    assert len(vectors) + 1 == 1 << k
    return k


def local_tag_exists(n, w, k, blind_swaps):
    """Backtracking over ARBITRARY lane functions f_1..f_{n-1} (f_0 = 0 w.l.o.g.)
    with k-bit outputs; the tag is their XOR. Each blind swap (i, j, a, b) needs
    f_i(a)^f_j(a) != f_i(b)^f_j(b)."""
    cells = [(i, a) for i in range(1, n) for a in range(1 << w)]
    value = {(0, a): 0 for a in range(1 << w)}
    cons = {}
    for i, j, a, b in blind_swaps:
        quad = ((i, a), (j, a), (i, b), (j, b))
        for c in quad:
            cons.setdefault(c, []).append(quad)

    def fine(c):
        for p, q, r, t in cons.get(c, ()):
            if all(x in value for x in (p, q, r, t)) and value[p] ^ value[q] == value[r] ^ value[t]:
                return False
        return True

    def step(m):
        if m == len(cells):
            return True
        c = cells[m]
        # The value of f_1 at its first argument can be fixed (XOR a constant).
        for v in ((0,) if m == 0 else range(1 << k)):
            value[c] = v
            if fine(c) and step(m + 1):
                return True
            del value[c]
        return False
    return step(0)


def clique(adjacent):
    best = 0

    def grow(size, pool):
        nonlocal best
        best = max(best, size)
        while pool and size + len(pool) > best:
            v = pool.pop()
            grow(size+1, [u for u in pool if u in adjacent[v]])
    grow(0, sorted(adjacent, key=lambda v: len(adjacent[v])))
    return best


def colourable(adjacent, k):
    order = sorted(adjacent, key=lambda v: -len(adjacent[v]))
    colour = {}

    def step():
        rest = [v for v in order if v not in colour]
        if not rest:
            return True
        v = max(rest, key=lambda x: len({colour[u] for u in adjacent[x] if u in colour}))
        used = {colour[u] for u in adjacent[v] if u in colour}
        fresh = max(colour.values(), default=-1) + 1
        for c in range(min(k, fresh+1)):
            if c not in used:
                colour[v] = c
                if step():
                    return True
                del colour[v]
        return False
    return step()


def least_symbols(frames, joined):
    """Exact chromatic number of the confusion graph, component by component."""
    adjacent = {f: set() for f in frames}
    for f in frames:
        for h in joined(f):
            if h != f:
                adjacent[f].add(h)
    seen, worst = set(), 1
    for start in frames:
        if start in seen:
            continue
        part, stack = {start}, [start]
        while stack:
            for u in adjacent[stack.pop()]:
                if u not in part:
                    part.add(u)
                    stack.append(u)
        seen |= part
        sub = {v: adjacent[v] for v in part}
        k = max(worst, clique(sub))
        while not colourable(sub, k):
            k += 1
        worst = max(worst, k)
    return worst


def lane_local_boolean(n, w, blind_swaps):
    """Can one XOR bit with ARBITRARY (nonlinear) lane functions detect?"""
    equations = [(i*2**w+a, j*2**w+a, i*2**w+b, j*2**w+b) for i, j, a, b in blind_swaps]
    # Every equation demands odd parity of four table entries: linear algebra.
    pivots = {}
    for eq in equations:
        row = 1 << (n*2**w)
        for p in eq:
            row ^= 1 << p
        body = row & ((1 << (n*2**w)) - 1)
        rhs = row >> (n*2**w)
        while body and body.bit_length() in pivots:
            other = pivots[body.bit_length()]
            body ^= other[0]
            rhs ^= other[1]
        if body:
            pivots[body.bit_length()] = (body, rhs)
        elif rhs:
            return False
    return True


def main():
    cases = nonlinear = 0
    for n, w, r in ((2, 2, 1), (2, 3, 2), (2, 4, 2), (2, 5, 3), (3, 2, 1), (3, 3, 1), (3, 3, 2),
                    (3, 4, 2), (4, 2, 1), (4, 3, 2), (5, 2, 1)):
        for g in range(1 << r | 1, 2 << r, 2):
            frames = list(product(range(1 << w), repeat=n))
            check = {f: crc(f, w, g) for f in frames}
            pairs = list(combinations(range(n), 2))
            swap = lambda f: {swapped(f, i, j) for i, j in pairs if check[swapped(f, i, j)] == check[f]}
            order = lambda f: {p for p in permutations(f) if check[p] == check[f]}
            s = w - r + max(excess(g, w, d) for d in range(1, n))
            logn = (n-1).bit_length()
            tag = least_symbols(frames, swap)
            assert n <= tag <= 1 << logn, (n, w, bin(g), tag)
            blind = {flat(f, w) ^ flat(h, w) for f in frames for h in swap(f)} - {0}
            assert linear_width(blind, n*w) == max(s, logn), (n, w, bin(g))
            blind_swaps = {(i, j, f[i], f[j]) for f in frames for i, j in pairs
                           if f[i] != f[j] and check[swapped(f, i, j)] == check[f]}
            assert lane_local_boolean(n, w, blind_swaps) == (max(s, logn) <= 1), (n, w, bin(g))
            if n*(1 << w) <= 24:
                assert not local_tag_exists(n, w, max(s, logn) - 1, blind_swaps), (n, w, bin(g))
                nonlinear += 1
            blind = {flat(f, w) ^ flat(h, w) for f in frames for h in order(f)} - {0}
            assert subspace_dimension(blind) == (n-1)*w - r + excess(g, w, 1), (n, w, bin(g))
            print(f"n={n} w={w} g={g:b}: detect {tag} symbols, linear detect {max(s, logn)} bits, "
                  f"linear reorder {(n-1)*w - r + excess(g, w, 1)} bits")
            cases += 1
    print(f"{cases} complete small cases agree with the formulas; in {nonlinear} of them no "
          "lane-local XOR tag with arbitrary lane functions beats the bound by one bit")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require assertions. Disable Python optimization.")
    main()
