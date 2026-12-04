# Reordering four channels in recorded audio

These counts answer a separate question from the fixed-width one-swap theorem. If the four channels can arrive in any order, how many extra bits suffice to identify the original samples when the decoder knows the original frame CRC? The experiment computes a CRC in software for each deposited frame and tests all 24 channel permutations. The source WAVs supply sample values. The permutations are simulated, and these measurements do not estimate the frequency of hardware faults.

## Data and results

Bert De Coensel, Dick Botteldooren, Sun Kang and Timothy Van Renterghem deposited *Urban Soundscapes of the World*, version 1.0.0 (2023), under CC BY 4.0. The three ambisonic ZIPs contain 133 one-minute recordings of four-channel, 48 kHz, 24-bit PCM. This repository derives CRC ambiguity counts from those recordings. It distributes hashes and statistics. Download the three archives from the versioned record. File names, sizes, MD5 checksums and the three development recording IDs appear in [dataset.json](dataset.json). [Zenodo deposit](https://doi.org/10.5281/zenodo.10106181) · [Data license](https://creativecommons.org/licenses/by/4.0/)

For the example polynomial `0x10117`, the per-frame candidate-index fields total 264,738 bits across 383,040,000 frames when each frame can have its own permutation. Holding the unknown permutation constant within each consecutive, aligned pair gives four bits in total with the aligned-pair index. These totals describe the specified coding rules. A joint code across multiple blocks can have a different length. A sliding scan of all 383,039,867 overlapping two-frame windows finds ten for which more than one payload fits. Four of those start at an aligned pair boundary. The sliding three-frame scan finds zero payload-ambiguous windows among 383,039,734 windows. Those observations describe this corpus.

The scanner compares unaugmented polynomial remainders. Multiplication by the usual augmentation factor is invertible for every odd generator here, so the equality checks are identical for augmented CRCs. Each frame supplies four little-endian 24-bit sample patterns in file channel order. In the CRC polynomial the first channel is the most significant word.

In either block model, let K count the **distinct** original payloads consistent with the observed samples and stored frame CRCs. A rank among these candidates uses ceil(log2 K) bits. Repeated words can leave several channel mappings with the same payload. The scan counts each distinct payload once and resets at recording boundaries. The bit totals exclude CRC storage, framing, padding and protection of the extra information.

[recordings.json](recordings.json) gives per-recording results for four polynomials and SHA-256 digests for each WAV and its interleaved PCM bytes. The field `zip_crc32` is the ZIP member's integrity checksum. [summary.json](summary.json) aggregates all 133 files and the 130 held-out files. The fields `single_hist` and `pair_hist` map K to the number of frames or aligned two-frame blocks. The sequence `windows` covers lengths 2, 3, 4 and 8, in that order. Each entry counts first the windows admitting multiple mappings and then those admitting multiple distinct payloads. The scan checks every offset within each file.

## Reproduction

From the repository root, check the per-recording arithmetic and both summary tables offline with Python 3.10 or newer.

```sh
python3 experiment/check.py
```

To recompute R0054, place its deposited archive, `ambisonics_51to80.zip`, in a local directory. Raw replay requires Python 3.12 or newer because the source files use WAVE_FORMAT_EXTENSIBLE headers. The command compiles the scanner with a C++20 compiler, checks the archive against the deposit, verifies the WAV and PCM hashes, scans every sample and compares all four CRC results. Use `--cxx clang++` or `--cxx g++` to select a compiler. [Python wave documentation](https://docs.python.org/3/library/wave.html)

```sh
python3 experiment/check.py --archives /path/to/archives --recording R0054
```

To check all files, put all three ZIPs in that directory (4.15 GB total). Each recording is processed separately. To check a WAV already extracted from the deposit, supply its recording ID.

```sh
python3 experiment/check.py --archives /path/to/archives
python3 experiment/check.py --wav /path/to/R0054_segment_ambisonics.wav --recording R0054
```
