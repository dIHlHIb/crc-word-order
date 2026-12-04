"""Check the published audio aggregates or regenerate them from deposited waveforms."""
import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import wave
import zipfile

HERE = Path(__file__).resolve().parent
LENGTHS = (2, 3, 4, 8)
GENERATORS = ("0x10117", "0x11021", "0x18005", "0x1002d")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load_json(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def member_name(n):
    return f"R{n:04d}_segment_ambisonics.wav"


def aggregate(rows):
    totals = {}
    for g in GENERATORS:
        hists = {"single_hist": Counter(), "pair_hist": Counter()}
        bits = {"single_bits": 0, "pair_bits": 0}
        windows = [[0, 0] for _ in LENGTHS]
        for row in rows:
            result = row["polynomials"][g]
            location = f"{row['member']} {g}"
            require(set(result) == set(hists) | set(bits) | {"windows"}, location)
            frames = row["frames"]
            for kind, groups in (("single", frames), ("pair", (frames + 1) // 2)):
                hist = result[f"{kind}_hist"]
                for size, amount in hist.items():
                    require(size in {str(i) for i in range(1, 25)}
                            and type(amount) is int and amount > 0, location)
                require(sum(hist.values()) == groups, f"{location}: {kind} histogram")
                total_bits = sum((int(size) - 1).bit_length() * n for size, n in hist.items())
                count = result[f"{kind}_bits"]
                require(type(count) is int and count == total_bits, f"{location}: {kind} bits")
                hists[f"{kind}_hist"].update(hist)
                bits[f"{kind}_bits"] += count
            for out, length, counts in zip(windows, LENGTHS, result["windows"], strict=True):
                maps, changed = counts
                require(type(maps) is int and type(changed) is int
                        and 0 <= changed <= maps <= max(0, frames - length + 1), location)
                out[0] += maps
                out[1] += changed
        totals[g] = {**hists, **bits, "windows": windows}
    return totals


def check_manifest(spec, rows):
    expected_names = [member_name(i) for i in range(1, 134)]
    require([r["member"] for r in rows] == expected_names, "expected one entry per recording, R0001 through R0133")
    require(tuple(spec["generators"]) == GENERATORS, "generator list changed")
    require(spec["development"] == ["R0001", "R0051", "R0081"], "development split changed")
    for row in rows:
        require(type(row["frames"]) is int and row["frames"] == 2880000, row["member"])
        require(set(row["polynomials"]) == set(GENERATORS), row["member"])
        for key, length in (("wav_sha256", 64), ("pcm_sha256", 64), ("zip_crc32", 8)):
            require(re.fullmatch(f"[0-9a-f]{{{length}}}", row[key]), f"{row['member']}: {key}")
    held_out = [r for r in rows if r["member"].split("_")[0] not in spec["development"]]
    expected = {"all": aggregate(rows), "held_out": aggregate(held_out)}
    require(expected == load_json("summary.json"), "summary differs from per-recording counts")
    print(f"Matched both summaries for {len(rows)} recordings, {sum(r['frames'] for r in rows):,} frames, four CRCs.")


def verify_wav(data, record, scanner):
    require(hashlib.sha256(data).hexdigest() == record["wav_sha256"], "WAV SHA-256 mismatch")
    with wave.open(io.BytesIO(data)) as stream:
        require((stream.getnchannels(), stream.getsampwidth(), stream.getframerate(),
                 stream.getcomptype()) == (4, 3, 48000, "NONE"), "unexpected WAV format")
        frames = stream.getnframes()
        pcm = stream.readframes(frames)
    require(frames == record["frames"] and len(pcm) == 12 * frames, "truncated or incorrect PCM frame count")
    require(hashlib.sha256(pcm).hexdigest() == record["pcm_sha256"], "PCM SHA-256 mismatch")
    actual = json.loads(subprocess.check_output([scanner], input=pcm))
    require(actual == {k: record[k] for k in ("frames", "polynomials")}, record["member"] + ": rescan differs")
    print("Reproduced", record["member"], flush=True)


def scan_archives(folder, spec, records, selected, scanner):
    seen = set()
    for meta in spec["archives"]:
        name = meta["name"]
        first, last = map(int, re.fullmatch(r"ambisonics_(\d+)to(\d+)\.zip", name).groups())
        expected = {member_name(i) for i in range(first, last + 1)}
        if selected and selected not in expected:
            continue
        path = folder / name
        require(path.stat().st_size == meta["size"], f"{name}: file size")
        with path.open("rb") as f:
            require(hashlib.file_digest(f, "md5").hexdigest() == meta["md5"], f"{name}: Zenodo MD5")
        with zipfile.ZipFile(path) as z:
            names = [n for n in z.namelist() if n.lower().endswith(".wav")
                     and not any(s.startswith((".", "__MACOSX")) for s in Path(n).parts)]
            require(len(names) == len(expected) and set(names) == expected, f"{name}: unexpected members")
            for member in sorted(names):
                if selected and member != selected:
                    continue
                require(member not in seen, f"{member}: duplicate recording")
                require(f"{z.getinfo(member).CRC:08x}" == records[member]["zip_crc32"], f"{member}: ZIP CRC32")
                verify_wav(z.read(member), records[member], scanner)
                seen.add(member)
    require(seen == ({selected} if selected else set(records)), "archive coverage mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group()
    src.add_argument("--archives", type=Path, help="directory with the deposited ZIPs")
    src.add_argument("--wav", type=Path, help="one extracted WAV; supply --recording")
    parser.add_argument("--recording", help="scan one recording, for example R0054")
    parser.add_argument("--cxx", default="c++", help="C++20 compiler executable")
    args = parser.parse_args()
    if args.recording and not (args.wav or args.archives):
        parser.error("--recording requires --wav or --archives")
    if args.wav and not args.recording:
        parser.error("--wav requires --recording")
    if (args.wav or args.archives) and sys.version_info < (3, 12):
        parser.error("raw replay requires Python 3.12+ to read the deposited WAVE_FORMAT_EXTENSIBLE files")
    spec = load_json("dataset.json")
    rows = load_json("recordings.json")
    records = {r["member"]: r for r in rows}
    check_manifest(spec, rows)
    if not (args.wav or args.archives):
        return
    selected = None if not args.recording else f"{args.recording}_segment_ambisonics.wav"
    if selected and selected not in records:
        parser.error("unknown recording ID")
    with tempfile.TemporaryDirectory() as tmp:
        scanner = Path(tmp) / "scanner"
        subprocess.run([args.cxx, "-std=c++20", "-O2", str(HERE / "scan.cpp"), "-o", str(scanner)], check=True)
        if args.wav:
            verify_wav(args.wav.read_bytes(), records[selected], scanner)
        else:
            scan_archives(args.archives, spec, records, selected, scanner)


if __name__ == "__main__":
    main()
