# External review record

This candidate contains a mathematical note, a certificate for each of the 32,768 original generators, a full-word RTL example and an optional recording study. The internal checks below were run on 4 December 2026. Three AI reviewers examined the mathematics, related work and reproducibility separately. Independent human peer review and a determination of priority remain open.

| Claim or artifact | Evidence |
| --- | --- |
| Finite-family equality of lower and upper bounds | The independent least-common-multiple verifier obtained rank 48 for all 229,376 restrictions. Starting from an empty build directory, the C++20 search regenerated the entire certificate CSV byte for byte. |
| Choice of seven difference spaces and original CRC rank | The bit-serial implementation in [tools/crosscheck.py](tools/crosscheck.py) computes differences from actual position permutations. All 17 nonidentity permutations at distance at most two passed for 19 generators representing all 15 attained widths. An independent polynomial-factor count matches the entire width histogram. |
| Unrestricted optimum | The 12-element equal-CRC clique has 66 pairs with intersecting reception sets. The candidate tag has no collision within any one-swap reception set across all 256 four-lane value combinations over a four-symbol ordered alphabet, covering every ordering and equality pattern. |
| Four-bit hardware | Yosys SAT was used for all seven channel operations. Each miter leaves all 96 data bits and all 16 CRC port bits free and compares every restored bit to the corresponding source bit. The implementation uses 14 of its 16 tag values. |
| Adversarial verifier inputs | For g = 0x10117 the false degree-33 witness x^33 + 1 was rejected. For g = 0x10001 the false degree-48 witness x^48 + 1 was also rejected. Negative witness integers and extra CSV columns were rejected. |
| Recording study | All three deposited archives were checked against their size and MD5, then all 133 WAV and PCM SHA-256 digests were verified. The candidate scanner reproduced every stored result for all four polynomials on 383,040,000 frames. A separate reviewer also recomputed R0054 from its archive and tested the scanner on small synthetic frames, repeated words and truncated input. |
| Attribution | The cited four-symbol permutation result, the polynomial kernel lemma and the discussion of multiple CRCs were checked against their sources. The note identifies which ingredients have published precedents. See the [references in the note](NOTE.md). |

To challenge the main claim, start with sections 2 and 3 of the [note](NOTE.md). The two steps worth independent scrutiny are the reduction from pairs of possible source frames to seven difference spaces, and whether full rank on each space certifies correction even with repeated words. The finite check and independent sample computation can be run with `make check`. Run `make regenerate` to reproduce the full table and `make rtl` to check the actual decoder.

The recording study uses computed frame CRCs and simulated reorderings. Its counts concern the specified candidate-index coding rule. No board measurements, timing claims or real-world fault-rate estimates are part of this candidate. The experiment README identifies the data authors and the original deposit.

## Extension: detection and arbitrary reordering (28 December 2026)

AI systems produced the extension in [EXTENSION.md](EXTENSION.md). An independent AI review followed the internal checks below. There has been no human review.
- Exhaustive enumeration covered 19 small parameter sets and included a search over arbitrary lane functions in 9 of them.
- CRC ranks and polynomial gcd calculations agreed for all 32,768 generators.
- A separate checker verified the 3-to-8-lane label tables.
- Kernel-only Lean proofs established the three worked numbers (2, 9 and 57 bits).
