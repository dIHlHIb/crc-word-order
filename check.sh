#!/bin/sh
# Copyright 2026 dIHlHIb. MIT.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C CC=cc
test "$(cat lean-toolchain)" = leanprover/lean4:v4.19.0
run_lean() {
    lean -j1 "$@"
}
case "$(run_lean --version)" in
    "Lean (version 4.19.0,"*) ;;
    *) echo 'Lean 4.19.0 required' >&2; exit 1 ;;
esac
bad='(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|unsafe|implemented_by|ofReduceBool|ofReduceNat|notation|macro|elab|extern|opaque|run_tac|set_option[[:space:]]+debug)([^[:alnum:]_]|$)'
if grep -nE "$bad" lean/*.lean; then exit 1; fi
# Only the named blocks may invoke Lean's native decision procedure.
blocks="Batch0 Batch4096 Batch8192 Batch12288 Batch16384 Batch20480 Batch24576 Batch28672"
for src in lean/*.lean; do
    base=${src##*/}
    unit=${base%.lean}
    case " $blocks " in
        *" $unit "*)
            test "$(grep -c native_decide "$src")" -eq 1
            grep -Eq '^  rows_correct [0-9]+ [0-9]+ data[0-9]+ \(by native_decide\)$' "$src"
            ;;
        *) if grep -n native_decide "$src"; then exit 1; fi ;;
    esac
done
prefix=$(run_lean --print-prefix)
tmp=.check.$$
mkdir "$tmp"
trap 'rm -f "$tmp"/*.lean "$tmp"/*.olean "$tmp"/*.c "$tmp"/Verify.so "$tmp"/log; rmdir "$tmp"' 0
trap 'exit 1' HUP INT TERM
cp lean/*.lean "$tmp/"
(
    cd "$tmp"
    LEAN_PATH=.
    export LEAN_PATH
    build() {
        echo "Checking $1"
        unit=$1
        shift
        native=0
        case " $blocks Family " in *" $unit "*) native=1 ;; esac
        run_lean -R . -o "$unit.olean" "$@" "$unit.lean" > log 2>&1 || { cat log; exit 1; }
        cat log
        expected=$(grep -c '^#print axioms ' "$unit.lean")
        awk -v expected="$expected" -v native="$native" '
        /depends on axioms:/ {
            sub(/^.*depends on axioms: /,"")
            if (native) {
                if ($0 !~ /Lean\.ofReduceBool/) exit 1
                sub(/Lean\.ofReduceBool, /,"")
                sub(/, Lean\.ofReduceBool/,"")
            }
            if ($0 !~ /^\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/) exit 1
            n++
        }
        /does not depend on any axioms/ { n++ }
        /warning:|error:/ { exit 1 }
        END { if (n != expected || n < 1) exit 1 }' log
    }
    mutate() {
        sed "$2" "$1.lean" > Mutant.lean
        if cmp -s "$1.lean" Mutant.lean; then echo 'No mutation' >&2; exit 1; fi
        if run_lean Mutant.lean > log 2>&1; then
            echo "Mutation survived in $1" >&2
            exit 1
        fi
        grep -Eq '^Mutant.lean:[0-9]+:[0-9]+: error:' log || { cat log; exit 1; }
        if grep -Ei 'timeout|out of memory|unknown (module|identifier)|unexpected token|stack overflow' log
        then exit 1; fi
        echo "Rejected $1 mutation $2"
    }
    # Compile only C emitted by the pinned Lean toolchain, from these
    # copied sources. The three small independent inverse checks use
    # the kernel without loading the compiled checker.
    for unit in Swap Minimum Spaces Check Polynomial Bound Second Gcd Eliminate Verify
    do
        build "$unit" -c "$unit.c"
    done
    cc -O3 -fPIC -shared -I"$prefix/include" -L"$prefix/lib/lean" \
        -Wl,-rpath,"$prefix/lib/lean" Swap.c Minimum.c Spaces.c Check.c \
        Polynomial.c Bound.c Second.c Gcd.c Eliminate.c Verify.c -lleanshared -o Verify.so
    for unit in $blocks; do build "$unit" --plugin=./Verify.so; done
    build Family
    for unit in G10001 G10003 G10117 Detect Reorder; do build "$unit"; done
    mutate Minimum '/^theorem minimum /s/12 ≤ N/13 ≤ N/'
    mutate Minimum '/^theorem bits /s/4 ≤ b/3 ≤ b/'
    mutate Family '/^theorem linear_minimum /s/32 + gcdDegree/31 + gcdDegree/'
    mutate Detect '/^    (h : Detects 0x10117 (LaneXor f)) : 9 ≤ k/s/9 ≤ k/10 ≤ k/'
    mutate Detect '/^    (∃ tag : Message → Fin N, Detects g tag) ↔ 4 ≤ N/s/4 ≤ N/5 ≤ N/'
    mutate Reorder '/^theorem reorder_minimum /s/57 ≤ n/58 ≤ n/'
)
