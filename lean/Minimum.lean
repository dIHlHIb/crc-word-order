import Swap
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

def Generator (g : Nat) := 2^16 ≤ g ∧ g < 2^17 ∧ g % 2 = 1

-- Binary long division. Visit bits 16+n-1 down to 16.
def strip (g : Nat) : Nat → Nat → Nat
  | 0, w => w
  | n+1, w => strip g n (if w.testBit (16+n) then w ^^^ (g * 2^n) else w)

abbrev Residue := BitVec 16
def remainder (g : Nat) (w : Word) : Residue := BitVec.ofNat 16 (strip g 8 w.toNat)

def shift (g : Nat) : Nat → Residue → Residue
  | 0, r => r
  | n+1, r => shift g n (BitVec.ofNat 16 (strip g 1 (r.toNat * 2)))

-- x^16 times the message, lane 0 most significant. Reduce lane by
-- lane and add the four shifted residues in the polynomial quotient.
def crc (g : Nat) (x : Frame Word) : Residue :=
  shift g 88 (remainder g x.a) ^^^ shift g 64 (remainder g x.b) ^^^
  shift g 40 (remainder g x.c) ^^^ shift g 16 (remainder g x.d)

theorem zero_strip (g n : Nat) : strip g n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [strip, ih]

theorem zero_shift (g n : Nat) : shift g n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift]; exact ih

def letters (g : Nat) (i : Fin 3) : Word := BitVec.ofNat 24 (g * i.val)

theorem top (w n : Nat) (h : 2^n ≤ w) (h' : w < 2^n + 2^n) :
    w.testBit n = true := by
  have he : w = 2^n + (w - 2^n) := by omega
  conv => lhs; rw [he, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
  rfl

theorem three (g : Nat) (hg : Generator g) (i : Fin 3) :
    remainder g (letters g i) = 0 := by
  obtain ⟨lo,hi,_⟩ := hg
  have bound : g * i.val < 2^24 := by
    have h := Nat.mul_le_mul_left g (show i.val ≤ 2 by omega)
    omega
  unfold remainder letters
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have cases3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases3 with h|h|h
  · simp [h, zero_strip]
  · simp [h, strip, top g 16 lo (by omega),
      Nat.testBit_lt_two_pow (show g < 2^17 by omega),
      Nat.testBit_lt_two_pow (show g < 2^18 by omega),
      Nat.testBit_lt_two_pow (show g < 2^19 by omega),
      Nat.testBit_lt_two_pow (show g < 2^20 by omega),
      Nat.testBit_lt_two_pow (show g < 2^21 by omega),
      Nat.testBit_lt_two_pow (show g < 2^22 by omega),
      Nat.testBit_lt_two_pow (show g < 2^23 by omega)]
  · simp [h, strip, top (g*2) 17 (by omega) (by omega),
      Nat.testBit_lt_two_pow (show g*2 < 2^18 by omega),
      Nat.testBit_lt_two_pow (show g*2 < 2^19 by omega),
      Nat.testBit_lt_two_pow (show g*2 < 2^20 by omega),
      Nat.testBit_lt_two_pow (show g*2 < 2^21 by omega),
      Nat.testBit_lt_two_pow (show g*2 < 2^22 by omega),
      Nat.testBit_lt_two_pow (show g*2 < 2^23 by omega)]

theorem zero_crc (g : Nat) (hg : Generator g) (x : Frame (Fin 3)) :
    crc g (lift (letters g) x) = 0 := by
  simp only [crc, lift, three g hg, zero_shift]; rfl

theorem letters_inj (g : Nat) (hg : Generator g) (i j : Fin 3)
    (he : letters g i = letters g j) : i = j := by
  obtain ⟨lo,hi,_⟩ := hg
  have bound (k : Fin 3) : g * k.val < 2^24 := by
    have h := Nat.mul_le_mul_left g (show k.val ≤ 2 by omega)
    omega
  have h := congrArg BitVec.toNat he
  simp only [letters, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound _)] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) h)

def layout (i : Fin 12) : Frame (Fin 3) :=
  [⟨0,0,1,2⟩,⟨0,0,2,1⟩,⟨0,1,0,2⟩,⟨0,1,2,0⟩,⟨0,2,0,1⟩,⟨0,2,1,0⟩,
   ⟨1,0,0,2⟩,⟨1,0,2,0⟩,⟨1,2,0,0⟩,⟨2,0,0,1⟩,⟨2,0,1,0⟩,⟨2,1,0,0⟩][i.val]

def meet (x y : Frame (Fin 3)) :=
  ops.any fun s => ops.any fun t => decide (act x s = act y t)

set_option maxHeartbeats 1000000 in
theorem clique : ∀ i j : Fin 12, (layout i = layout j → i = j) ∧
    meet (layout i) (layout j) = true := by decide +kernel

-- Delete the last input and its image. Fill the hole in the target
-- by moving the last value there if necessary.
theorem capacity {m n : Nat} (f : Fin m → Fin n)
    (hi : ∀ x y, f x = f y → x = y) : m ≤ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f 0)
    | succ n =>
      let a := f (Fin.last m)
      let b (x : Fin m) := f x.castSucc
      have ne (x : Fin m) : (b x).val ≠ a.val := by
        intro he
        have h := hi x.castSucc (Fin.last m) (Fin.ext he)
        have hh := congrArg Fin.val h
        simp at hh
        omega
      let cut (x : Fin m) : Fin n :=
        ⟨if (b x).val = n then a.val else (b x).val, by have := ne x; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih cut
      intro x y he
      have h := congrArg Fin.val he
      simp only [cut] at h
      have hx := ne x
      have hy := ne y
      have e : b x = b y := Fin.ext (by split at h <;> split at h <;> omega)
      exact Fin.ext (congrArg (fun u : Fin (m+1) => u.val) (hi x.castSucc y.castSucc e))

def Possible (g N : Nat) :=
  ∃ extra : Frame Word → Fin N, Recovers (fun x => (crc g x, extra x))

theorem lower (g N : Nat) (hg : Generator g) (ok : Possible g N) : 12 ≤ N := by
  obtain ⟨extra,h⟩ := ok
  apply capacity (fun i => extra (lift (letters g) (layout i)))
  intro i j he
  obtain ⟨hinj,hm⟩ := clique i j
  simp only [meet, List.any_eq_true, decide_eq_true_eq] at hm
  obtain ⟨s,_,t,_,hs⟩ := hm
  have eq := h (lift (letters g) (layout i)) (lift (letters g) (layout j)) s t
    (by rw [← lift_act, ← lift_act, hs])
    (Prod.ext (by simp [zero_crc g hg]) he)
  apply hinj
  cases hx : layout i; cases hy : layout j
  rw [hx,hy] at eq
  simp only [lift, Frame.mk.injEq] at eq ⊢
  exact ⟨letters_inj g hg _ _ eq.1, letters_inj g hg _ _ eq.2.1,
    letters_inj g hg _ _ eq.2.2.1, letters_inj g hg _ _ eq.2.2.2⟩

theorem minimum (g N : Nat) (hg : Generator g) : Possible g N ↔ 12 ≤ N := by
  refine ⟨lower g N hg, fun h => ?_⟩
  refine ⟨fun x => Fin.castLE h (tag x), ?_⟩
  intro x y s t hc he
  exact upper x y s t hc (Fin.ext (congrArg (fun p => p.2.val) he))

theorem bits (g b : Nat) (hg : Generator g) : Possible g (2^b) ↔ 4 ≤ b := by
  rw [minimum g _ hg]
  constructor
  · intro h
    by_cases hb : b ≤ 3
    · have := Nat.pow_le_pow_right (by decide : (0:Nat) < 2) hb
      omega
    · omega
  · intro hb
    exact Nat.le_trans (by decide : 12 ≤ 2^4) (Nat.pow_le_pow_right (by decide) hb)

example : Generator 0x10117 ∧ Possible 0x10117 12 := by
  have h : Generator 0x10117 := by unfold Generator; decide
  exact ⟨h, (minimum _ _ h).mpr (by decide)⟩

#print axioms minimum
#print axioms bits
end Swap
