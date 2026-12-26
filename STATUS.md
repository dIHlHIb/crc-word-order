# Lean status for the fixed CRC note

dIHlHIb · MIT, as in LICENSE

**Main theorem: proved, trusting eight named `native_decide` computations.** `Swap.minimum`/`Swap.bits` (12 symbols, 4 bits) are kernel-only. `Swap.linear_minimum` (32 + deg gcd(g, x^48 + 1) for all 32,768 generators) relies on `Swap.batch0` … `Swap.batch28672`, which are checked by compiled code, not by the kernel. Agreement with external serial CRC implementations is not claimed.

The model has four ordered 24-bit values. `Swap.act` lists identity and the six exchanges, including exchanges of equals. `Swap.Recovers` says that equal trusted fields and a common observation imply equal sources. `Swap.Generator` uses the full integer representation of the polynomial. `Swap.crc` reduces each lane by binary long division and shifts its residue by 88, 64, 40 or 16 places, then XORs. This implements the polynomial convention directly. Equality with an external serial implementation is not claimed.

| Claim | Status and Lean result |
| --- | --- |
| Recovery by comparing sources in one ball | PROVED by `Swap.recovery_iff`. |
| Unrestricted minimum for every allowed generator | PROVED by `Swap.minimum` and `Swap.bits`. An alphabet of size N works exactly when N ≥ 12, hence b fixed bits work exactly when b ≥ 4. |
| Upper and lower constructions | PROVED by `Swap.upper`, `Swap.zero_crc`, `Swap.clique` and `Swap.lower`. Ranks count strictly smaller entries. The kernel checks the supplied coloring on all four-symbol observations and checks common observations for all ordered pairs of the twelve layouts. |
| Seven spaces, both implications | PROVED by `Swap.cover`, `Swap.realize`, `Swap.seven` and `Swap.crc_binary`. The criterion is injectivity on each copy of 48 bits for any XOR-linear joint field. |
| Rank bound | PROVED by `Swap.lower_rank` and `Swap.at_least_32`. Any r-bit lossless compression of the old image on the opposite pairs forces at least 48 − r extra bits. In particular 32 is necessary universally. |
| Certificate method | PROVED by `Swap.columns`, `Swap.left_correct`, `Swap.certified` and `Swap.compressed`. The kernel checks left inverses on the 48 columns of each joint restriction, and compression followed by restoration on the old opposite-pair columns. |
| Generator-dependent lower bound | PROVED by `Swap.gcd_spec` and `Swap.gcd_lower` for every allowed g. `Swap.gcdDegree` is the greatest degree of a monic common divisor of g and x^48 + 1. `Swap.Span` encodes a product as the XOR of selected shifts. For every such divisor, `Swap.image` proves divisibility of the old opposite-pair residues, and `Swap.high_injective` proves their high bits suffice. |
| Exact linear optimum and second CRC for every allowed g | PROVED by `Swap.family`, `Swap.linear_minimum` and `Swap.second_exists`. The kernel proves `Swap.test_correct`, `Swap.verify_correct`, `Swap.rows_correct` and `Swap.full`. The eight native checks below discharge the finite input. |
| Independent checks of the examples | PROVED with the kernel by `Swap.G10003.sharp` for 32, `Swap.G10117.sharp` for 33 and `Swap.G10001.sharp` for 48. Each namespace also has `valid` and `works` for the actual generators from the note. The supplementary polynomials are 0x100200001, 0x200000005 and 0x1d4a8f02755cd respectively. |
| General ideal dimension formula at other widths, histogram, correspondence with external files, RTL and recording study | NOT covered. |

## Checking all generators

The table in Lean lists a second generator, a common factor and two quotients in decimal. The original generator at index i is 65537 + 2i. The checker tests both polynomial products and the degrees, then eliminates columns for all seven restrictions. Its common factor gives a lower bound on the gcd degree. Recovery at the corresponding width, together with the general lower bound, forces equality. Neither parsing nor the supplied numbers are trusted as mathematical facts. The theorem does not depend on reading a CSV file at build time.

The kernel proof of `Swap.no_kernel` works by projecting away one pivot column at a time. `Swap.cached_eq` proves the stored lane computations agree with direct evaluation. At the scale of 229,376 restrictions the full calculation exceeds the kernel resource budget. Exactly eight uses of `native_decide` rely on Lean's compiler and `Lean.ofReduceBool`. In order of 4,096-row blocks they are `Swap.batch0`, `Swap.batch4096`, `Swap.batch8192`, `Swap.batch12288`, `Swap.batch16384`, `Swap.batch20480`, `Swap.batch24576` and `Swap.batch28672`. Only these batches and their family corollaries may print that extra dependency.

Run `sh check.sh` with Lean 4.19.0 and a C compiler named `cc`. The script builds copied sources with Lean 4.19.0 core and Std, compiles the Lean-generated checker with cc, audits dependencies and rejects changes to 13 symbols, three bits and 31 plus the gcd degree. The three independent inverse checks load no compiled checker.
