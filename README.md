# Swapped words under a fixed CRC-16: detect, correct, repair

A frame contains n ≥ 2 lanes, each carrying one w-bit word. The sender computes a cyclic redundancy check (CRC) and a second, fixed-length field called a tag. Both reach the receiver intact. The words can change places, and equal values may repeat. The goal is to detect one swap of unequal words, recover the original values after at most one swap, or recover them after any reordering. We count extra bits beyond the existing CRC. The table gives the minimum for each task in the worked example.

We use binary generator polynomials g of degree r with constant term 1. Lane 0 comes first and the most significant bit of each word comes first. The worked example has four 24-bit lanes and a 16-bit CRC with g = 0x10117 (including the leading term). A binary-linear tag preserves bitwise XOR.

| Task, four 24-bit lanes, CRC 0x10117 kept | Any added field | Added field built from lanes |
| --- | --- | --- |
| **Detect** one swap of two unequal words (new) | **2 bits** | **9 bits**: XOR of one function per lane, each function arbitrary |
| **Correct** one swap | 4 bits | 33 bits, binary-linear ([NOTE.md](NOTE.md)) |
| **Repair** any reordering (new) | 5 bits | **57 bits**, binary-linear |

**New in this version.**

1. *Detecting one swap* ([EXTENSION.md §1](EXTENSION.md)). For w > r every detecting tag needs at least n values. The minimum width is ⌈log₂ n⌉ bits. A tag based on the ranks of the words achieves this even without the CRC. For a tag formed by XOR of one function per lane, the minimum is max(s, ⌈log₂ n⌉) bits. Here s = w − r + max over 1 ≤ d < n of deg gcd(g, x^{wd} + 1). It is the largest dimension, over lane gaps d, of the space of word differences the CRC misses. The worked example gives 2 and 9 bits. Over all 32,768 allowed degree-16 generators, the lane-local width ranges from 8 to 24 bits.
2. *Repairing any order with a linear field* ([EXTENSION.md §2](EXTENSION.md)). For n lanes with w ≥ deg g, the exact width is (n − 1)w − deg g + deg gcd(g, x^w + 1). For the worked case that is 57, attained by the second CRC x^57 + x + 1.
3. *Correcting one swap on more lanes* ([EXTENSION.md §3](EXTENSION.md)). For w ≥ r + 2 the tag needs at least n(n − 1) values. The tables attain this bound for 3 to 6 lanes (3, 4, 5 and 5 bits). For 7 lanes the minimum is 6 bits. For 8 lanes the bounds here give 6 or 7 bits.

**Original result, single-swap correction.** For four 24-bit words, the minimum supplementary binary-linear width is **32 + deg gcd(g, x^48 + 1)** for every monic degree-16 generator g with constant coefficient one. For each of the 32,768 choices of g, a corresponding second CRC attains the minimum. With unrestricted tags the exact minimum is 12 symbols, or 4 bits.

[Technical note (PDF)](output/pdf/fixed-crc-word-swaps.pdf) · [Proof and references (text)](NOTE.md) · [Detection and reordering (text)](EXTENSION.md) · [Certificate table](certificates/crc16-w24.csv) · [Review record](REVIEW.md)

**How this was made.** AI systems produced the proofs, programs and text for dIHlHIb. The checks include exhaustive small cases, an independent AI review and the Lean proofs below. There has been no human review or journal peer review.

## Lean proofs

Lean 4.19.0 proves the unrestricted minimum of 12 symbols and the binary-linear minimum of 32 + deg gcd(g, x^48 + 1) for every allowed generator. The general lower bound, the recovery criterion and the certificate checker use only the kernel. The full family upper bound uses eight named native computations for the 32,768 witnesses. The three examples in the note also have separate kernel-only proofs. Lean does not cover other word widths, the histogram, agreement of its polynomial CRC with external serial implementations or files, the RTL or the recording study. See [Lean status](STATUS.md) for proof names, trust assumptions and the check command (`sh check.sh`).

For four 24-bit lanes the new Lean proofs use the kernel, with no `native_decide` or added axioms.
- For every allowed degree-16 generator the minimum for detecting one swap of unequal words is 4 values, or 2 bits (`Swap.detect_minimum`, `Swap.detect_bits`).
- For 0x10117 there is a k-bit lane-local XOR tag that detects every swap of unequal words together with the CRC if and only if k ≥ 9. The lane functions may be nonlinear (`Swap.local_minimum`).
- For 0x10117 there is a k-bit binary-linear tag that recovers the sequence together with the CRC after any reordering if and only if k ≥ 57 (`Swap.reorder_minimum`).

The general formulas for other n, w and g, the census, and the 3-to-8-lane tables are proved by hand or computed. They are not formalized.

## Reproduce

From the repository root, with Make and Python 3.10+ (standard library only), run

```sh
make check
```

This checks every certificate through polynomial least common multiples and binary rank, tests the unrestricted codec on all order and equality patterns, and cross-checks the archived counts for the optional recording experiment. For the new results it also does three things:
- recomputes the detection census for all 32,768 generators, by rank and by gcd;
- checks the 57-bit witness and every 3-to-8-lane labeling;
- runs the exhaustive small-case attack (`tools/order_attack.py`).

The same command also computes a bit-serial CRC for representatives of every attained correction width, directly composes swap operations and derives the correction histogram by polynomial factor counts. The main mathematical verifier can also run on its own with `python3 verify.py`. The Lean build is a separate command and can take considerably longer.

| Additional check | Command | Dependency |
| --- | --- | --- |
| Generate every certificate again and byte-compare the CSV | `make regenerate` | C++20 compiler |
| Prove the full-word RTL decoder for identity and all six swaps | `make rtl` | Yosys on PATH, or set `YOSYS=/path/to/yosys` |
| Inspect or recompute the recording experiment | See [experiment instructions](experiment/README.md) | Python 3.12+, C++20 and local source WAV/archives for raw replay |

## Read a certificate

```text
generator,min_existing_rank,linear_lower_bits,additional_crc,attempts
10117,15,33,200000005,3
```

Polynomials use full hexadecimal notation, including the leading bit. For g = 0x10117 the minimum rank of the old CRC over the seven two-edge difference spaces is 15. The added width must therefore be at least 48 − 15 = 33. The second generator 0x200000005 attains 33. The final column counts search attempts in the supplied enumeration and does not affect validity.

- [verify.py](verify.py) implements the independent certificate check and the exact 12-symbol reference tag.
- [src/search.cpp](src/search.cpp) generates candidates and computes the two remainders separately.
- [rtl/full24.v](rtl/full24.v) implements a 4-bit, 14-symbol comparison tag and decoder. Lane 0 occupies the least significant 24 input bits. The decoder retains the CRC input for interface compatibility and ignores it. A separate [CRC module](rtl/frame_crc.v) documents the serial bit convention.
- [experiment/](experiment/) contains a separate study of variable-length fields under arbitrary reordering. The mathematical result can be reproduced without recordings.

## Limits

- One fault model throughout. Whole lanes are reordered. Payload words and check fields stay intact. Both ends agree on lane numbering and bit order. Bit errors, lost or duplicated lanes, and faults before the CRC is computed are outside the model.
- The detection bounds assume w > r. The linear reordering formula assumes w ≥ r. Shorter words can need fewer bits.
- Exact numbers are worst-case widths of a fixed field. They say nothing about circuit area, timing, or how often lanes swap in real hardware.
- These results leave the 8-lane single-swap width between 6 and 7 bits when w ≥ r + 2.

## Closest earlier work

- Weighted check sums with distinct position weights are a classical way to catch transpositions, for example Egghe and Rousseau (2001, Theorem 1). The field-weighted constructions here follow that pattern. Here the weights are applied to frame ranks or to CRC-blind projections.
- Zero-error coding with side information as graph colouring is Witsenhausen's (1976).
- Bedratyuk (arXiv:2607.13208, 2026) studies the transposition graph on words with fixed multiplicities. One edge represents a swap. Without the CRC, the conflict graph for **correction** in [EXTENSION.md §3](EXTENSION.md) is its square. Distinct orders conflict if they are one or two swaps apart. With the CRC, only equal-CRC pairs still conflict.
- Codes in S4 and S5 at transposition distance three are in Abiad et al. (arXiv:2611.14819, 2026, Propositions 18 and 19).
- Using a second CRC beside a first is discussed in the FAA report by Koopman, Driscoll and Hall (2015, §5.7).
- Position-dependent markers for word order appear in US patent 5,931,967 (1999).

These results concern the extra width when the original CRC is fixed. We make no claim of priority or of an exhaustive literature search.

The short note states which parts overlap known results. No priority or peer-review claim is made. Original project material uses the [MIT License](LICENSE). The [data attribution](experiment/README.md) documents the source and licensing of the recording-derived material.

To rebuild the PDF from its Markdown source, install ReportLab (the archived copy uses 4.4.9) and run `python3 tools/build_pdf.py`. The verification commands above use the standard library.
