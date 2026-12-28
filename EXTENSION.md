# Detecting a swap, and repairing any order, with a fixed CRC

dIHlHIb · MIT, as in LICENSE · AI-generated · No human review

This note extends the single-swap correction result in [NOTE.md](NOTE.md). A frame has n ≥ 2 lanes, each a w-bit word. Form the message polynomial M over GF(2) by taking lane 0 first and the most significant bit of each word first. The kept CRC is x^r M mod g, where g has degree r and constant term 1. We use zero offsets throughout. Fixed initial or final offsets cancel when comparing equal-length frames. The CRC and the added tag are computed on the original order and arrive intact. Only the lane order can change. Equal values may repeat.

The worked instance throughout is four 24-bit lanes with g = 0x10117 (full notation, x^16 + x^8 + x^4 + x^2 + x + 1).

## 1. Detecting one swap

**Model.** At most one pair of unequal words changes places. The receiver accepts exactly when the recomputed CRC and tag both match the trusted fields. A detecting tag must make the receiver reject every changed frame in this model.

For a gap d = |i − j| between the exchanged lanes, write Δ for the XOR of the two words. The CRC difference is a unit times (1 + x^{wd}) Δ, so the CRC misses the exchange exactly when Δ lies in

K_d = { Δ : deg Δ < w, h_d divides Δ },  h_d = g / gcd(g, 1 + x^{wd}).

If w ≥ r, then dim K_d = s_d = w − r + deg gcd(g, x^{wd} + 1). Put s = max over 1 ≤ d < n of s_d.

**Theorem 1.** Suppose w > r.

(a) Every detecting tag needs at least n values. The minimum fixed width is ⌈log₂ n⌉ bits. In particular, for four lanes, no tag with two or three values suffices.

(b) Suppose the tag is an XOR of n lane functions, T(x) = f_0(x_0) ⊕ … ⊕ f_{n−1}(x_{n−1}), and each f_i is arbitrary, possibly nonlinear. Then the least width is exactly max(s, ⌈log₂ n⌉) bits.

For the instance, s_1 = s_2 = s_3 = 9, because gcd(g, x^{24d} + 1) = x + 1 for d = 1, 2, 3. So 2 bits suffice and are necessary, while a lane-local XOR tag needs exactly 9.

*Proof of (a), lower bound.* Since deg g = r < w, g is itself a word. Let F_m be the frame with g in lane m and zero elsewhere, for m = 0, …, n − 1. Every F_m has CRC 0, and any two of them differ by exchanging an unequal pair of lanes. A detecting tag therefore gives the n frames n different values.

*Upper bound.* Let k = ⌈log₂ n⌉. For each lane i, let R_i count the words in the frame strictly smaller than its word, with multiplicity. Thus 0 ≤ R_i < n. Equal words have equal ranks and unequal words have distinct ranks. A swap preserves the multiset, so each rank moves with its word. Fix a binary basis of GF(2^k) and use the k bits of each rank as its coordinates. Give the lanes distinct labels c_i in that field and send T = Σ c_i R_i. Swapping unequal words in lanes i and j changes T by (c_i + c_j)(R_i + R_j). Both factors are nonzero, so the product is nonzero. The CRC is unused.

*Proof of (b), lower bound s.* Take lanes i, j at a gap d with s_d = s, and keep every other lane zero. Every exchange between i and j of two unequal words from K_d is invisible to the CRC. Put H = f_i ⊕ f_j. Exchanging a and b changes T by H(a) ⊕ H(b). So H must be injective on the 2^s elements of K_d, and k ≥ s. The lower bound ⌈log₂ n⌉ is case (a).

*Upper bound.* Let k = max(s, ⌈log₂ n⌉). Let P keep the s lowest bits of a word, pad with zeros to k bits and use these as coordinates in a binary basis of GF(2^k). This makes P binary-linear. Send T = Σ c_i P(x_i) with distinct labels c_i. An exchange changes T by (c_i + c_j) P(Δ). P is injective on every K_d. A member is h_d v with deg v < s_d ≤ s, and h_d(0) = 1. If its s lowest coefficients vanished, x^s would divide v, so v = 0. Hence P(Δ) ≠ 0 whenever the CRC missed a nonzero Δ. ∎

**Census.** For four 24-bit lanes, the lane-local width over all 32,768 generators of degree 16 is

| bits | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 24 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| generators | 12,096 | 6,048 | 6,048 | 3,024 | 2,268 | 1,134 | 945 | 470 | 336 | 168 | 99 | 54 | 36 | 24 | 1 | 17 |

`tools/extension_check.py` computes each nullity twice, by the rank of the real CRC columns and by the gcd formula. The unrestricted width is 2 bits for every generator.

## 2. Repairing an arbitrary reordering with a linear tag

**Model.** The receiver must recover the original sequence of values after any lane permutation. Two sources can yield the same observed sequence exactly when one is a rearrangement of the other. The joint field (CRC and tag) must distinguish all distinct orders of each multiset. This is also exactly what is needed to detect every reordering that changes the sequence. Theorem 2 requires a binary-linear tag, meaning that it preserves XOR of the n·w data bits.

**Theorem 2.** For n ≥ 2 and w ≥ r, the least width of a binary-linear tag that, together with the kept CRC, recovers from every reordering is

(n − 1) w − r + deg gcd(g, x^w + 1).

For the instance this is 72 − 16 + 1 = **57**. The second CRC x^57 + x + 1 attains it.

*Proof.* Let Z consist of frames whose lanes XOR to zero. It has dimension (n − 1)w because the last lane is fixed by the others. Every difference between a frame and a rearrangement lies in Z. Conversely, for z in Z, set lane m to the XOR of z_0 through z_{m−1}, starting with zero in lane 0. The difference from the left rotation by one lane is z, including the last lane because the total XOR is zero. Thus a linear tag t works exactly when the joint map (CRC, t) has trivial kernel on Z. Equivalently, t must be injective on K, the kernel of the CRC restricted to Z.

The dimension of K is (n − 1)w − ρ, where ρ is the CRC rank on Z. Adjacent equal-word pairs with all other lanes zero span Z. For example, add the pair on lanes i and i+1 with value z_0 ⊕ … ⊕ z_i for each 0 ≤ i < n − 1 to obtain z. The CRC of such a pair is a unit times (1 + x^w) times its value. Since w ≥ r, the value covers every residue modulo g. Even one adjacent pair therefore gives the whole ideal generated by gcd(g, 1 + x^w) in GF(2)[x]/(g). Its dimension is ρ = r − deg gcd(g, x^w + 1). A linear map injective on K needs at least dim K bits. To attain that width, extend a basis of K to a basis of the entire frame space and send the coordinates belonging to the basis of K. ∎

The unrestricted version is classical counting. If 2^{w−r} ≥ n, then n distinct multiples of g give n! frames with CRC 0 that are all rearrangements of each other, so ⌈log₂ n!⌉ bits are needed. Indexing the distinct rearrangements of the observed multiset achieves this. For four lanes that is 5 bits against 57 linear bits.

## 3. Correcting one swap on more lanes

With n lanes, one exchange of any two lanes may occur, and the receiver must recover the original sequence. Two sources are confusable exactly when each is at most one exchange away from a common observation.

**Lower bound, n(n − 1) values, for w ≥ r + 2.** Use n − 2 zero lanes, one lane g and one lane x·g. All n(n − 1) placements have CRC 0. Any two placements are at most two exchanges apart, so their one-exchange balls meet.

**Upper bounds.** The tags in `extension/lanes.csv` ignore the CRC. Sort distinct word values by decreasing multiplicity, breaking ties by increasing word value. Assign symbols 0, 1, … in that order. Their multiplicities give the shape. Each row lists one byte per distinct symbol arrangement in lexicographic order, encoded as two hex digits. The tag is the value of that byte. The receiver knows the multiset and can repeat the same assignment. It tests the observed order and every single swap, keeping distinct sequences. Exactly one has the transmitted tag because the labels within each such set are distinct. `tools/extension_check.py` checks this for every shape from 3 to 8 lanes. The heuristic search that found the labels is unnecessary for verification and is omitted.

| lanes | lower bound | labels used (max over shapes) | bits |
|---|---|---|---|
| 3 | 6 | 6 | 3 |
| 4 | 12 | 12 | 4 |
| 5 | 20 | 20 | 5 |
| 6 | 30 | 30 | 5 |
| 7 | 42 | 51 | 6 |
| 8 | 56 | 68 | 6 or 7 (open) |

For w ≥ r + 2 the number of values is exact for three to six lanes. Seven lanes need exactly six bits because 32 < 42 ≤ 51 ≤ 64. For eight lanes the bounds here leave a one-bit gap. A labelling with at most 64 values for each shape would settle it at six bits.

## 4. What was attacked

- `tools/order_attack.py` enumerates all frames for 19 combinations of n, w and g, using every allowed generator for each of 11 selected triples of lane count, word width and CRC degree. It uses polynomial long division and checks four quantities against the bounds.
  - The minimum number of tag values for detecting one swap is computed by exact graph colouring. Two frames are adjacent when one swap connects them and their CRCs agree.
  - The minimum binary-linear detection width is found by exhaustive row search.
  - The minimum binary-linear reordering width is computed from the dimension of the CRC-invisible differences after checking closure under XOR.
  - In nine cases the program also searches for an XOR tag with arbitrary lane functions and one bit fewer than claimed. None works.

  All checks passed.
- For the worked example, both tags caught 3,066 CRC-invisible swaps, one sampled frame for each of 511 nonzero differences on each of six lane pairs. The 2-bit tag also passed on all 256 frames over a four-letter alphabet, covering every tie pattern.
- The rank and gcd calculations agree for every lane pair of all 32,768 generators.

## 5. Earlier work

These ingredients are standard: weighted check sums with distinct weights (Egghe and Rousseau 2001), side-information colouring (Witsenhausen 1976), the transposition graph of a multiset (Bedratyuk 2026), rank and nullity of multiplication in GF(2)[x]/(g), and counting arguments for permutation indices. What this note adds is the exact widths once a given CRC is kept, plus the lane-local separation. See the README for the full list. Priority is not claimed.

## 6. Limits

Only whole lanes may move. The payload words and check fields must stay intact. The results exclude bit errors, lost or inserted lanes and mislabelling before the CRC is computed. They give no fault rates. Theorem 1 assumes w > r and Theorem 2 assumes w ≥ r. For shorter words the counts can be smaller. The tables for three to eight lanes were checked by computation outside Lean.
