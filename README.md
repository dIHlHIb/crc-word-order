# Correcting a word swap with a fixed CRC-16

Four 24-bit words may be disturbed by at most one exchange of two positions. With the original 16-bit CRC kept, the smallest fixed supplementary field that recovers the original sequence of values is 4 bits. If the supplementary field must be binary-linear in the original 96 bits, the optimal width depends on the CRC polynomial. This repository provides the formula, complete certificates and independent verification methods.

For four 24-bit words, the minimum supplementary binary-linear width is **32 + deg gcd(g, x^48 + 1)** for every monic degree-16 generator g with constant coefficient one. For each of the 32,768 choices of g, a corresponding second CRC attains the minimum. With unrestricted tags the exact minimum is 12 symbols, or 4 bits. The receiver has trusted copies of both fields, knows the frame boundaries, and sees the original values in an order disturbed by at most one swap. Equal values may repeat.

[Technical note (PDF)](output/pdf/fixed-crc-word-swaps.pdf) · [Proof and references (text)](NOTE.md) · [Certificate table](certificates/crc16-w24.csv) · [Review record](REVIEW.md)

## Lean proofs

Lean 4.19.0 proves the unrestricted minimum of 12 symbols and the binary-linear minimum of 32 + deg gcd(g, x^48 + 1) for every allowed generator. The general lower bound, the recovery criterion and the certificate checker use only the kernel. The full family upper bound uses eight named native computations for the 32,768 witnesses. The three examples in the note also have separate kernel-only proofs. Lean does not cover other word widths, the histogram, agreement of its polynomial CRC with external serial implementations or files, the RTL or the recording study. See [Lean status](STATUS.md) for proof names, trust assumptions and the check command (`sh check.sh`).

## Reproduce

From the repository root, with Make and Python 3.10+ (standard library only), run

```sh
make check
```

This checks every certificate through polynomial least common multiples and binary rank, tests the unrestricted codec on all order and equality patterns, and cross-checks the archived counts for the optional recording experiment. A second check computes a bit-serial CRC for representatives of every attained width, directly composes swap operations, and derives the entire width histogram by polynomial factor counts. The main mathematical verifier can also run on its own with `python3 verify.py`.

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

The short note states which parts overlap known results. No priority or peer-review claim is made. Original project material uses the [MIT License](LICENSE). The [data attribution](experiment/README.md) documents the source and licensing of the recording-derived material.

To rebuild the PDF from its Markdown source, install ReportLab (the archived copy uses 4.4.9) and run `python3 tools/build_pdf.py`. The verification commands above use the standard library.
