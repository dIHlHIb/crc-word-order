"""Print the column lists used by lean/Detect.lean and lean/Reorder.lean.

Lean checks every list it uses, so nothing here is trusted; this only shows
where the numbers come from. Conventions follow lean/Minimum.lean: lane a is
most significant, the CRC is x^16 * M mod g, `mul cols v` XORs column k when
bit k of v is set, and `t ++ c` places t above c.
"""
G = 0x10117
W = 24


def mod(a, g):
    while a.bit_length() >= g.bit_length():
        a ^= g << (a.bit_length() - g.bit_length())
    return a


def clmul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def crc(lanes, g=G):
    m = 0
    for w in lanes:
        m = m << W | w
    return mod(m << (g.bit_length() - 1), g)


def second(lanes, h, b):
    m = 0
    for w in lanes:
        m = m << W | w
    return mod(m << b, h)


def gf512(a, b, poly=0b1000010001):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> 9:
            a ^= poly
    return out


def left_inverse(columns, width):
    """Rows: images of input unit vectors. Return images of output unit vectors
    under some linear L with L(columns[k]) = e_k."""
    pivots = {}                      # top bit -> (vector, combination)
    for k, v in enumerate(columns):
        combo = 1 << k
        while v and v.bit_length() in pivots:
            pv, pc = pivots[v.bit_length()]
            v ^= pv
            combo ^= pc
        assert v, "columns are dependent"
        pivots[v.bit_length()] = (v, combo)
    out = []
    for bit in range(width):
        v, combo = 1 << bit, 0
        while v:
            top = v.bit_length()
            if top not in pivots:
                v ^= 1 << (top - 1)   # outside the span: send to zero
                continue
            pv, pc = pivots[top]
            v ^= pv
            combo ^= pc
        out.append(combo)
    for k, c in enumerate(columns):
        acc = 0
        for bit in range(width):
            if c >> bit & 1:
                acc ^= out[bit]
        assert acc == 1 << k
    return out


def fmt(xs, per=8):
    items = [hex(x) for x in xs]
    return "[" + ",\n    ".join(", ".join(items[i:i+per]) for i in range(0, len(items), per)) + "]"


def main():
    # Detection: kernel of the CRC on an exchange of neighbouring lanes.
    x1 = 0b11                                  # gcd(g, x^24 + 1) = x + 1
    h1, r = 0, G
    q = 0
    while r.bit_length() >= x1.bit_length():   # h1 = g / (x + 1)
        s = r.bit_length() - x1.bit_length()
        q |= 1 << s
        r ^= x1 << s
    assert r == 0
    h1 = q
    blind = [h1 << m for m in range(9)]
    assert all(c < 1 << W and crc([c, c, 0, 0]) == 0 for c in blind)
    # Solve h1 * hinv = 1 mod x^9 bit by bit.
    hinv = 0
    for bit in range(9):
        if (clmul(h1, hinv) >> bit & 1) != (1 if bit == 0 else 0):
            hinv |= 1 << bit
    assert clmul(h1, hinv) & 511 == 1
    unblind = [clmul(1 << b, hinv) & 511 for b in range(W)]
    print("blindBasis :=", fmt(blind))
    print("unblindCols :=", fmt(unblind))
    labels = [0, 1, 2, 3]                      # 0, 1, x, x + 1 in GF(2^9)
    lane = [[gf512(c, 1 << b) if b < 9 else 0 for b in range(W)] for c in labels]
    for i in range(4):
        print(f"laneCols {i} :=", fmt(lane[i]))
    pairs = {"ab": (0, 1), "ac": (0, 2), "ad": (0, 3), "bc": (1, 2), "bd": (1, 3), "cd": (2, 3)}
    for name, (i, j) in pairs.items():
        cols = []
        for b in range(W):
            lanes = [0, 0, 0, 0]
            lanes[i] = lanes[j] = 1 << b
            tag = 0
            for k in range(4):
                tag ^= gf512(labels[k], lanes[k] & 511)
            cols.append(tag << 16 | crc(lanes))
        print(f"pairInv {name} :=", fmt(left_inverse(cols, 25)))
    # Any reordering: zero-sum frames <p0, p1, p2, p0+p1+p2>, p_k = bits 24k.. of p.
    h, b = (1 << 57) | 0b11, 57
    joint, old = [], []
    for bit in range(72):
        lanes = [0, 0, 0, 0]
        lanes[bit // W] = lanes[3] = 1 << (bit % W)
        old.append(crc(lanes))
        joint.append(second(lanes, h, b) << 16 | crc(lanes))
    assert all(bin(v).count("1") % 2 == 0 for v in old)
    print("reorderInv :=", fmt(left_inverse(joint, 73), 6))


if __name__ == "__main__":
    main()
