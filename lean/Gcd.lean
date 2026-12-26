import Bound
import Second
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

theorem unit_divides (w : Nat) : Divides 1 w := by
  have h (k u : Nat) (bound : u < 2^k) : Divides 1 u := by
    induction k generalizing u with
    | zero => simp at bound; subst u; exact Divides.zero _
    | succ k ih =>
      by_cases e : u < 2^k
      · exact ih _ e
      rw [Nat.pow_succ] at bound
      have lo : u-2^k < 2^k := by omega
      have hi := (Divides.self 1).shiftBy k
      rw [Nat.shiftLeft_eq,Nat.one_mul] at hi
      have eq : u = 2^k ^^^ (u-2^k) := by rw [← split_bit _ _ lo]; omega
      rw [eq]
      exact hi.add (ih _ lo)
  exact h w w Nat.lt_two_pow_self

-- The gcd degree is the greatest degree of a monic common divisor.
-- The common-divisor predicate uses binary polynomial multiplication,
-- independently of the CRC implementation and of any rank or tag.
theorem largest (g r : Nat) :
    ∃ d, d ≤ r ∧ Common g d ∧ ∀ e, e ≤ r → Common g e → e ≤ d := by
  classical
  induction r with
  | zero =>
    exact ⟨0,Nat.le_refl _,⟨1,by unfold Monic; decide,unit_divides _,unit_divides _⟩,
        fun _ le _ => le⟩
  | succ r ih =>
    by_cases h : Common g (r+1)
    · exact ⟨r+1,Nat.le_refl _,h,fun _ le _ => le⟩
    obtain ⟨d,le,hd,hmax⟩ := ih
    refine ⟨d,by omega,hd,?_⟩
    intro e he hp
    have ne : e ≠ r+1 := by intro eq; subst e; contradiction
    exact hmax e (by omega) hp

noncomputable def gcdDegree (g : Nat) : Nat := Classical.choose (largest g 16)

theorem gcd_spec (g : Nat) (hg : Generator g) :
    Common g (gcdDegree g) ∧ ∀ e, Common g e → e ≤ gcdDegree g := by
  obtain ⟨_,hc,m⟩ := Classical.choose_spec (largest g 16)
  exact ⟨hc,fun e he => m e (degree_le hg he) he⟩

theorem gcd_lower (g n : Nat) (hg : Generator g) (ok : Feasible g n) :
    32 + gcdDegree g ≤ n :=
  common_bound hg (gcd_spec g hg).1 ok

-- (1 + x^16)(1 + x^16 + x^32) = 1 + x^48.
theorem example_gcd : gcdDegree 0x10001 = 16 := by
  have g : Generator 0x10001 := by unfold Generator; decide
  have h := Divides.self 0x10001
  have hc : Common 0x10001 16 :=
    ⟨0x10001,by unfold Monic; decide,h,(h.add (h.shiftBy 16)).add (h.shiftBy 32)⟩
  exact Nat.le_antisymm (degree_le g (gcd_spec _ g).1) ((gcd_spec _ g).2 _ hc)


#print axioms gcd_spec
#print axioms gcd_lower
#print axioms example_gcd
end Swap
