import Check
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

-- Little-endian coefficients, including the leading 1.
def Monic (h d : Nat) := 2^d ≤ h ∧ h < 2^(d+1)

-- A binary polynomial times a multiplier of at most n bits.
-- At stage n the next coefficient either omits or includes x^n h.
inductive Span (h : Nat) : Nat → Nat → Prop
  | zero : Span h 0 0
  | skip {n w} : Span h n w → Span h (n+1) w
  | take {n w} : Span h n w → Span h (n+1) (w ^^^ (h <<< n))

def Divides (h w : Nat) := ∃ n, Span h n w

variable {h n w y d : Nat}

theorem Span.pad (p : Span h n w) {m : Nat} (le : n ≤ m) : Span h m w := by
  induction le with
  | refl => exact p
  | step _ ih => exact ih.skip

theorem nested_xor (u v a : Nat) :
    (u ^^^ a) ^^^ v = (u ^^^ v) ^^^ a := by
  rw [Nat.xor_assoc,Nat.xor_comm a v,← Nat.xor_assoc]

theorem xor_four (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc,← Nat.xor_assoc b,Nat.xor_comm b c,Nat.xor_assoc c,Nat.xor_assoc]

theorem Span.add (p : Span h n w) (q : Span h n y) : Span h n (w ^^^ y) := by
  induction p generalizing y with
  | zero => cases q; exact .zero
  | skip _ ih =>
    cases q with
    | skip q => exact (ih q).skip
    | take q => rw [← Nat.xor_assoc]; exact (ih q).take
  | take _ ih =>
    cases q with
    | skip q => rw [nested_xor]; exact (ih q).take
    | take q =>
      rw [xor_four,Nat.xor_self,Nat.xor_zero]
      exact (ih q).skip

theorem Divides.add (p : Divides h w) (q : Divides h y) : Divides h (w ^^^ y) := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  exact ⟨i+j,(hi.pad (by omega : i ≤ i+j)).add (hj.pad (by omega))⟩

theorem Divides.zero (h : Nat) : Divides h 0 := ⟨0,.zero⟩
theorem Divides.self (h : Nat) : Divides h h := by
  have hh : Span h 1 (0 ^^^ (h <<< 0)) := .take .zero
  exact ⟨1,by simpa using hh⟩

theorem Span.next (p : Span h n w) : Span h (n+1) (w <<< 1) := by
  induction p with
  | zero => exact .skip .zero
  | skip _ ih => exact ih.skip
  | take _ ih =>
    rw [Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
    exact ih.take

theorem Divides.shiftBy (p : Divides h w) (r : Nat) : Divides h (w <<< r) := by
  induction r with
  | zero => simpa using p
  | succ r ih =>
    obtain ⟨n,hn⟩ := ih
    rw [Nat.shiftLeft_add]
    exact ⟨n+1,hn.next⟩

theorem Monic.shiftBy (p : Monic h d) (r : Nat) : Monic (h <<< r) (d+r) := by
  unfold Monic
  rw [Nat.shiftLeft_eq,show d+r+1 = d+1+r by omega,Nat.pow_add,Nat.pow_add]
  exact ⟨Nat.mul_le_mul_right _ p.1, Nat.mul_lt_mul_of_pos_right p.2 (Nat.two_pow_pos _)⟩

theorem leading (p : Monic h d) : h.testBit d = true := by
  apply top _ _ p.1
  have hh := p.2
  rw [Nat.pow_succ] at hh
  omega

theorem raise (p : Monic h d) (lo : w < 2^d) : Monic (w ^^^ h) d := by
  have hu : w < 2^(d+1) := Nat.lt_trans lo (Nat.lt_of_le_of_lt p.1 p.2)
  refine ⟨Nat.le_of_not_lt ?_, Nat.xor_lt_two_pow hu p.2⟩
  intro hv
  have e := Nat.testBit_lt_two_pow hv
  rw [Nat.testBit_xor,Nat.testBit_lt_two_pow lo,leading p] at e
  contradiction

-- The highest selected shift cannot be canceled by smaller shifts.
theorem Span.bounds (p : Span h n w) (mon : Monic h d) :
    w < 2^(d+n) ∧ (w = 0 ∨ 2^d ≤ w) := by
  induction p with
  | zero => exact ⟨Nat.two_pow_pos _,Or.inl rfl⟩
  | @skip n w _ ih =>
    exact ⟨Nat.lt_of_lt_of_le ih.1 (Nat.pow_le_pow_right (by decide) (by omega)), ih.2⟩
  | @take n w _ ih =>
    have a := raise (mon.shiftBy n) ih.1
    exact ⟨a.2,Or.inr (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a.1)⟩

theorem Divides.small (p : Divides h w) (mon : Monic h d) (lt : w < 2^d) : w = 0 := by
  obtain ⟨n,hp⟩ := p
  exact (hp.bounds mon).2.resolve_right (Nat.not_le.mpr lt)

-- Multiply an already divisible polynomial by the 16-bit residue r.
-- Only the special factor 1 + x^48 is needed here.
theorem opposite (p : Divides h (2^48 ^^^ 1)) (k r : Nat) (hr : r < 2^k) :
    Divides h ((r <<< 48) ^^^ r) := by
  induction k generalizing r with
  | zero =>
    simp at hr
    subst r
    exact Divides.zero h
  | succ k ih =>
    by_cases lo : r < 2^k
    · exact ih _ lo
    rw [Nat.pow_succ] at hr
    have hs : r-2^k < 2^k := by omega
    have e : r = 2^k ^^^ (r-2^k) := by rw [← split_bit _ _ hs]; omega
    have t := p.shiftBy k
    rw [Nat.shiftLeft_xor_distrib,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.mul_comm (2^48),← Nat.shiftLeft_eq] at t
    rw [e,Nat.shiftLeft_xor_distrib,xor_four]
    exact t.add (ih _ hs)

#print axioms Divides.small
#print axioms opposite
end Swap
