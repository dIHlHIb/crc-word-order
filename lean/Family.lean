import Batch0
import Batch4096
import Batch8192
import Batch12288
import Batch16384
import Batch20480
import Batch24576
import Batch28672
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

theorem family (g : Nat) (hg : Generator g) : Sharp g :=
  full (join (join (join batch0 batch4096) (join batch8192 batch12288)) (join (join batch16384 batch20480) (join batch24576 batch28672))) g hg

theorem linear_minimum (g : Nat) (hg : Generator g) : Optimal g (32 + gcdDegree g) :=
  (family g hg).1

theorem second_exists (g : Nat) (hg : Generator g) :
    ∃ h, Monic h (32 + gcdDegree g) ∧ h % 2 = 1 ∧
      Recovers (joint g (second (32 + gcdDegree g) h)) := (family g hg).2

#print axioms family
#print axioms linear_minimum
#print axioms second_exists
end Swap
