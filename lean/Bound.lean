import Polynomial
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

variable {h g d : Nat}

-- One register update changes x*r by a multiple of g.
theorem tick (hg : Generator g) (r : Residue) :
    let u := r.toNat <<< 1
    let v := (BitVec.ofNat 16 (strip g 1 (r.toNat*2))).toNat
    v ^^^ u = 0 ∨ v ^^^ u = g := by
  let u := r.toNat * 2
  have hu : u < 2^17 := by have := r.isLt; unfold u; omega
  have gm : Monic g 16 := ⟨hg.1,hg.2.1⟩
  have hs : r.toNat <<< 1 = u := Nat.shiftLeft_eq _ _
  change (BitVec.ofNat 16 (strip g 1 u)).toNat ^^^ (r.toNat <<< 1) = 0 ∨
    (BitVec.ofNat 16 (strip g 1 u)).toNat ^^^ (r.toNat <<< 1) = g
  rw [hs,strip,strip,BitVec.toNat_ofNat]
  by_cases lo : u < 2^16
  · left
    simp [Nat.testBit_lt_two_pow lo,Nat.mod_eq_of_lt lo]
  · right
    have hbit := top u 16 (by omega) (by omega)
    have small : u ^^^ g < 2^16 := by
      have ht := Nat.xor_lt_two_pow hu gm.2
      apply Nat.lt_of_not_ge
      intro he
      have hit := top (u ^^^ g) 16 he (by omega)
      rw [Nat.testBit_xor,hbit,leading gm] at hit
      contradiction
    simp [hbit,Nat.mod_eq_of_lt small]
    rw [nested_xor,Nat.xor_self,Nat.zero_xor]

theorem congruent_shift (hg : Generator g) (div : Divides h g) (r : Residue) (n : Nat) :
    Divides h ((shift g n r).toNat ^^^ (r.toNat <<< n)) := by
  induction n generalizing r with
  | zero => simpa [shift] using Divides.zero h
  | succ n ih =>
    let v : Residue := BitVec.ofNat 16 (strip g 1 (r.toNat*2))
    have m : Divides h (v.toNat ^^^ (r.toNat <<< 1)) := by
      rcases tick hg r with z|z
      · rw [show v.toNat ^^^ (r.toNat <<< 1) = 0 from z]; exact Divides.zero h
      · rw [show v.toNat ^^^ (r.toNat <<< 1) = g from z]; exact div
    have e := (ih v).add (m.shiftBy n)
    rw [Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add,Nat.add_comm 1,
      Nat.xor_assoc,← Nat.xor_assoc (v.toNat <<< n),Nat.xor_self,Nat.zero_xor] at e
    exact e

theorem pair_multiple (hg : Generator g) (d1 : Divides h g) (d2 : Divides h (2^48 ^^^ 1))
    (n : Nat) (x : Residue) :
    Divides h ((shift g (48+n) x).toNat ^^^ (shift g n x).toNat) := by
  have a := congruent_shift hg d1 x (48+n)
  have b := congruent_shift hg d1 x n
  have c := (opposite d2 16 _ x.isLt).shiftBy n
  rw [Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add] at c
  have link {u v w : Nat} (e : Divides h (u ^^^ v)) (e' : Divides h (v ^^^ w)) :
      Divides h (u ^^^ w) := by
    have r := e.add e'
    rw [Nat.xor_assoc,← Nat.xor_assoc v,Nat.xor_self,Nat.zero_xor] at r
    exact r
  rw [Nat.xor_comm] at b
  exact link (link a c) b

theorem image (hg : Generator g) (d1 : Divides h g) (d2 : Divides h (2^48 ^^^ 1))
    (x : Input) : Divides h (restrict (crc g) .ac_bd x).toNat := by
  simp only [restrict,embed,crc,BitVec.toNat_xor]
  rw [Nat.xor_assoc _ (shift g 40 _).toNat, xor_four]
  exact (pair_multiple hg d1 d2 40 _).add (pair_multiple hg d1 d2 16 _)

-- Keep the coefficients at d,...,15. A nonzero multiple of h
-- cannot be supported strictly below d.
def high (d : Nat) (x : Residue) := x.extractLsb' d (16-d)

theorem high_injective (hd : d ≤ 16) (mon : Monic h d) (x y : Residue)
    (hx : Divides h x.toNat) (hy : Divides h y.toNat) (e : high d x = high d y) : x = y := by
  have zero : (x ^^^ y).extractLsb' d (16-d) = 0#(16-d) := by
    rw [BitVec.extractLsb'_xor,BitVec.xor_eq_zero_iff]; exact e
  have hw := congrArg BitVec.toNat zero
  have bound : (x ^^^ y).toNat / 2^d < 2^(16-d) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.sub_add_cancel hd]
    exact (x ^^^ y).isLt
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt bound] at hw
  have small : (x ^^^ y).toNat < 2^d := by
    have h' := (Nat.div_lt_iff_lt_mul (x := (x ^^^ y).toNat) (y := 1)
      (Nat.two_pow_pos d)).mp (by rw [hw]; simp)
    simpa using h'
  have dm : Divides h (x ^^^ y).toNat := by rw [BitVec.toNat_xor]; exact hx.add hy
  exact BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq (dm.small mon small))

def Common (g d : Nat) := ∃ h, Monic h d ∧ Divides h g ∧ Divides h (2^48 ^^^ 1)

theorem degree_le (hg : Generator g) (hc : Common g d) : d ≤ 16 := by
  obtain ⟨h,mon,d1,_⟩ := hc
  by_cases he : 17 ≤ d
  · have e := d1.small mon (Nat.lt_of_lt_of_le hg.2.1 (Nat.pow_le_pow_right (by decide) he))
    have := hg.1; omega
  · omega

theorem common_bound {n : Nat} (hg : Generator g) (hc : Common g d) (ok : Feasible g n) :
    32 + d ≤ n := by
  classical
  have le := degree_le hg hc
  obtain ⟨h,mon,d1,d2⟩ := hc
  let inImage (a : BitVec (16-d)) (x : Residue) := Divides h x.toNat ∧ high d x = a
  let restore (a : BitVec (16-d)) := if p : ∃ x, inImage a x then Classical.choose p else 0
  have inv (x : Residue) (hx : Divides h x.toNat) : restore (high d x) = x := by
    have p : ∃ y, inImage (high d x) y := ⟨x,hx,rfl⟩
    unfold restore
    rw [dif_pos p]
    exact high_injective le mon _ _ (Classical.choose_spec p).1 hx (Classical.choose_spec p).2
  have lb := lower_rank g ok (high d) restore (fun x => inv _ (image hg d1 d2 x))
  omega

#print axioms common_bound
end Swap
