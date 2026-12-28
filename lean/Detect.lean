import Check
/- Copyright 2026 dIHlHIb. MIT.
   Detecting one exchange of two unequal lanes when the CRC is kept. -/
namespace Swap
open Op

-- A tag detects exchanges if every exchange of two unequal lanes that the
-- CRC misses changes the tag. (`act x s ≠ x` excludes `keep` and equal words.)
def Detects {β : Type} (g : Nat) (tag : Message → β) : Prop :=
  ∀ (x : Message) (s : Op), act x s ≠ x → crc g (act x s) = crc g x → tag (act x s) ≠ tag x

/-! ## Unrestricted tags: four values, for every generator -/

-- Addition and multiplication in GF(4), elements 0, 1, x, x + 1.
def gadd (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
def gmul (a b : Fin 4) : Fin 4 :=
  ([0,0,0,0, 0,1,2,3, 0,2,3,1, 0,3,1,2] : List (Fin 4))[4*a.val+b.val]?.getD 0

-- Lane label times the lane's rank, summed in GF(4).
def weigh (y : Frame (Fin 4)) : Fin 4 :=
  gadd (gadd (gmul 0 y.a) (gmul 1 y.b)) (gadd (gmul 2 y.c) (gmul 3 y.d))

def weighRow (a : Fin 4) := four.all fun b => four.all fun c => four.all fun d =>
  ops.all fun s => decide (act ⟨a,b,c,d⟩ s = ⟨a,b,c,d⟩ ∨ weigh (act ⟨a,b,c,d⟩ s) ≠ weigh ⟨a,b,c,d⟩)

theorem weigh_table : four.all weighRow = true := by decide +kernel

theorem weigh_detects (y : Frame (Fin 4)) (s : Op) (h : act y s ≠ y) :
    weigh (act y s) ≠ weigh y := by
  have t := weigh_table
  simp only [List.all_eq_true, weighRow, decide_eq_true_eq] at t
  obtain ⟨a,b,c,d⟩ := y
  exact (t _ (mem_four a) _ (mem_four b) _ (mem_four c) _ (mem_four d) _ (mem_ops s)).resolve_left h

def rankTag (x : Message) : Fin 4 := weigh (lift (rank x) x)

-- Two bits detect every exchange of unequal words, whatever the CRC.
theorem rank_detects (g : Nat) : Detects g rankTag := by
  intro x s hne _ he
  apply weigh_detects (lift (rank x) x) s
  · intro hy
    apply hne
    rw [← lift_act] at hy
    exact reflect _ _ (rank x) (lanes x) (perm x s) (List.Perm.refl _) (rank_inj x) hy
  · have e := he
    simp only [rankTag, rank_act, lift_act] at e
    exact e

def spot (i : Fin 4) : Frame (Fin 3) :=
  [⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩][i.val]

theorem spot_move : ∀ i j : Fin 4, i ≠ j →
    (ops.any fun s => decide (act (spot i) s = spot j)) = true := by decide +kernel

theorem spot_inj : ∀ i j : Fin 4, spot i = spot j → i = j := by decide +kernel

theorem lift_letters_inj (g : Nat) (hg : Generator g) (x y : Frame (Fin 3))
    (he : lift (letters g) x = lift (letters g) y) : x = y := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨a',b',c',d'⟩ := y
  simp only [lift, Frame.mk.injEq] at he ⊢
  exact ⟨letters_inj g hg _ _ he.1, letters_inj g hg _ _ he.2.1,
    letters_inj g hg _ _ he.2.2.1, letters_inj g hg _ _ he.2.2.2⟩

-- The generator itself in one of four lanes: four frames, one CRC, and
-- any two differ by one exchange of unequal words.
theorem detect_lower (g N : Nat) (hg : Generator g) (tag : Message → Fin N)
    (h : Detects g tag) : 4 ≤ N := by
  apply capacity (fun i => tag (lift (letters g) (spot i)))
  intro i j he
  by_cases hij : i = j
  · exact hij
  exfalso
  have hm := spot_move i j hij
  simp only [List.any_eq_true, decide_eq_true_eq] at hm
  obtain ⟨s,_,hs⟩ := hm
  have hne : act (lift (letters g) (spot i)) s ≠ lift (letters g) (spot i) := by
    rw [← lift_act, hs]
    intro e
    exact hij (spot_inj _ _ (lift_letters_inj g hg _ _ e)).symm
  have hc : crc g (act (lift (letters g) (spot i)) s) = crc g (lift (letters g) (spot i)) := by
    rw [← lift_act, zero_crc g hg, zero_crc g hg]
  apply h _ s hne hc
  rw [← lift_act, hs]
  exact he.symm

theorem detect_minimum (g N : Nat) (hg : Generator g) :
    (∃ tag : Message → Fin N, Detects g tag) ↔ 4 ≤ N := by
  constructor
  · rintro ⟨tag,h⟩; exact detect_lower g N hg tag h
  · intro hN
    refine ⟨fun x => Fin.castLE hN (rankTag x), ?_⟩
    intro x s hne hc he
    have e := congrArg Fin.val he
    simp only [Fin.coe_castLE] at e
    exact rank_detects g x s hne hc (Fin.ext e)

theorem detect_bits (g b : Nat) (hg : Generator g) :
    (∃ tag : Message → BitVec b, Detects g tag) ↔ 2 ≤ b := by
  have conv : (∃ tag : Message → BitVec b, Detects g tag) ↔ 4 ≤ 2^b := by
    rw [← detect_minimum g _ hg]
    constructor
    · rintro ⟨tag,h⟩
      exact ⟨fun x => (tag x).toFin, fun x s hne hc he => h x s hne hc (BitVec.toFin_inj.mp he)⟩
    · rintro ⟨tag,h⟩
      exact ⟨fun x => BitVec.ofFin (tag x),
        fun x s hne hc he => h x s hne hc (congrArg BitVec.toFin he)⟩
  rw [conv]
  constructor
  · intro h
    by_cases hb : b ≤ 1
    · have := Nat.pow_le_pow_right (by decide : (0:Nat) < 2) hb
      omega
    · omega
  · intro hb
    exact Nat.le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hb)

/-! ## Lane-local XOR tags: nine bits for g = 0x10117 -/

-- Arbitrary, even nonlinear, functions of single lanes combined by XOR.
def LaneXor {k : Nat} (f : Fin 4 → Word → BitVec k) (x : Message) : BitVec k :=
  f 0 x.a ^^^ f 1 x.b ^^^ f 2 x.c ^^^ f 3 x.d

-- Multiples of h1 = g / (x + 1) of degree < 24: 512 words whose exchange
-- between lanes a and b the CRC cannot see.
def blindBasis : List Word := [0xff0d, 0x1fe1a, 0x3fc34, 0x7f868, 0xff0d0, 0x1fe1a0, 0x3fc340, 0x7f8680,
    0xff0d00]
def blind (u : BitVec 9) : Word := mul blindBasis u
-- Multiplication by the inverse of h1 modulo x^9, a left inverse.
def unblindCols : List (BitVec 9) := [0x19d, 0x13a, 0x74, 0xe8, 0x1d0, 0x1a0, 0x140, 0x80,
    0x100, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def unblind (w : Word) : BitVec 9 := mul unblindCols w

theorem unblind_blind : ∀ u, unblind (blind u) = u :=
  columns (f := fun u => unblind (blind u)) (g := id)
    (by intro u v; simp only [unblind, blind, mul_add _ _ _])
    (fun _ _ => rfl) (by decide +kernel)

theorem blind_pair (u v : BitVec 9) :
    (⟨blind (u ^^^ v), blind (u ^^^ v), 0, 0⟩ : Message) =
      dx ⟨blind u, blind u, 0, 0⟩ ⟨blind v, blind v, 0, 0⟩ := by
  simp [dx, blind, mul_add _ _ _]

theorem blind_crc : ∀ u, crc 0x10117 ⟨blind u, blind u, 0, 0⟩ = 0 :=
  columns (f := fun u => crc 0x10117 ⟨blind u, blind u, 0, 0⟩) (g := fun _ => 0)
    (by intro u v; dsimp only; rw [blind_pair, crc_binary])
    (by intro _ _; simp) (by decide +kernel)

theorem xor_swap {k : Nat} (A B C D : BitVec k) (e : A ^^^ B = C ^^^ D) :
    C ^^^ B = A ^^^ D := by
  have h : (A ^^^ B) ^^^ (C ^^^ D) = 0#k := by rw [e, BitVec.xor_self]
  calc C ^^^ B = (C ^^^ B) ^^^ ((A ^^^ B) ^^^ (C ^^^ D)) := by rw [h, BitVec.xor_zero]
    _ = A ^^^ D := by ac_nf; simp only [cancel]

theorem local_lower (k : Nat) (f : Fin 4 → Word → BitVec k)
    (h : Detects 0x10117 (LaneXor f)) : 9 ≤ k := by
  let H (u : BitVec 9) : BitVec k := f 0 (blind u) ^^^ f 1 (blind u)
  have inj (u v : BitVec 9) (e : H u = H v) : u = v := by
    by_cases huv : u = v
    · exact huv
    exfalso
    let x : Message := ⟨blind u, blind v, 0, 0⟩
    have hx : act x ab ≠ x := by
      intro e'
      simp only [act, x, Frame.mk.injEq] at e'
      apply huv
      rw [← unblind_blind u, ← unblind_blind v, e'.2.1]
    have hc : crc 0x10117 (act x ab) = crc 0x10117 x := by
      have d : dx (act x ab) x = ⟨blind (v ^^^ u), blind (v ^^^ u), 0, 0⟩ := by
        simp [dx, act, x, blind, mul_add _ _ _, BitVec.xor_comm]
      have z := crc_binary 0x10117 (act x ab) x
      rw [d, blind_crc] at z
      exact (BitVec.xor_eq_zero_iff.mp z.symm)
    apply h x ab hx hc
    simp only [LaneXor, act, x]
    rw [xor_swap _ _ _ _ e]
  have hb : 2^9 ≤ 2^k := by
    apply capacity (fun i => (H (BitVec.ofFin i)).toFin)
    intro i j e
    exact congrArg BitVec.toFin (inj _ _ (BitVec.toFin_inj.mp e))
  apply Nat.le_of_not_lt
  intro hk
  have := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show k ≤ 8 by omega)
  omega

-- Lane i contributes (label i) * (low nine bits) in GF(2^9) = GF(2)[x]/(x^9+x^4+1),
-- labels 0, 1, x, x + 1. Written as columns, so each lane map is linear.
def laneCols : Fin 4 → List (BitVec 9)
  | 0 => [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
  | 1 => [0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80,
    0x100, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
  | 2 => [0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100,
    0x11, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
  | 3 => [0x3, 0x6, 0xc, 0x18, 0x30, 0x60, 0xc0, 0x180,
    0x111, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

def localTag : Message → BitVec 9 := LaneXor (fun i => mul (laneCols i))

theorem localTag_binary : Binary localTag := by
  intro x y
  simp only [localTag, LaneXor, dx, mul_add _ _ _]
  ac_rfl

def pairframe : Op → Word → Message
  | keep, _ => ⟨0,0,0,0⟩
  | ab, u => ⟨u,u,0,0⟩
  | ac, u => ⟨u,0,u,0⟩
  | ad, u => ⟨u,0,0,u⟩
  | bc, u => ⟨0,u,u,0⟩
  | bd, u => ⟨0,u,0,u⟩
  | cd, u => ⟨0,0,u,u⟩

theorem pairframe_xor (s : Op) (u v : Word) :
    pairframe s (u ^^^ v) = dx (pairframe s u) (pairframe s v) := by
  cases s <;> simp [pairframe, dx]

theorem pairframe_zero (s : Op) : pairframe s 0 = ⟨0,0,0,0⟩ := by cases s <;> rfl

theorem diff (x : Message) (s : Op) : ∃ u, dx (act x s) x = pairframe s u := by
  obtain ⟨a,b,c,d⟩ := x
  cases s
  · exact ⟨0, by simp [dx, act, pairframe]⟩
  · exact ⟨a ^^^ b, by simp [dx, act, pairframe, BitVec.xor_comm]⟩
  · exact ⟨a ^^^ c, by simp [dx, act, pairframe, BitVec.xor_comm]⟩
  · exact ⟨a ^^^ d, by simp [dx, act, pairframe, BitVec.xor_comm]⟩
  · exact ⟨b ^^^ c, by simp [dx, act, pairframe, BitVec.xor_comm]⟩
  · exact ⟨b ^^^ d, by simp [dx, act, pairframe, BitVec.xor_comm]⟩
  · exact ⟨c ^^^ d, by simp [dx, act, pairframe, BitVec.xor_comm]⟩

-- Left inverses of u ↦ (tag ++ CRC) of the pair frame, one per exchange.
def pairInv : Op → List Word
  | keep => []
  | ab => [0x0, 0x7bca00, 0x8c5e00, 0x9d6c00, 0xbf0800, 0xfbc000, 0x725000, 0x9f6a00,
    0xbb0400, 0xf3d800, 0x626000, 0xbf0a00, 0xfbc400, 0x725800, 0x9f7a00, 0xbb2400,
    0x8b8001, 0xe91a02, 0x2c2e04, 0x585c08, 0xb0b810, 0x9f6a20, 0xc0ce40, 0x7f8680,
    0xff0d00]
  | ac => [0x0, 0xad0800, 0x90200, 0xbf0c00, 0x2d0a00, 0xf71c00, 0xbd2a00, 0x294600,
    0xff8400, 0xac1a00, 0xb2600, 0xbb4400, 0x259a00, 0xe63c00, 0x9f6a00, 0x6dc600,
    0xa75108, 0x8b8001, 0xe91a02, 0x2c2e04, 0x585c08, 0xb0b810, 0x9f6a20, 0xc0ce40,
    0x7f8680]
  | ad => [0x0, 0x9a3600, 0x504000, 0x3ab600, 0xef5a00, 0xba9800, 0x111c00, 0xb80e00,
    0x143000, 0xb25600, 0x8000, 0x9b3600, 0x524000, 0x3eb600, 0xe75a00, 0xaa9800,
    0x6f97f0, 0xe417f1, 0xd0df3, 0x2123f7, 0x797fff, 0xc9c7ef, 0x56adcf, 0x96638f,
    0xe9e50f]
  | bc => [0x0, 0x1cea00, 0x253e00, 0x569600, 0xb1c600, 0x817c00, 0xe00800, 0x22e000,
    0x592a00, 0xaebe00, 0xbf8c00, 0x9de800, 0xd92000, 0x50b000, 0xbd8a00, 0x99e400,
    0x6f97f0, 0xe417f1, 0xd0df3, 0x2123f7, 0x797fff, 0xc9c7ef, 0x56adcf, 0x96638f,
    0xe9e50f]
  | bd => [0x0, 0xb1e200, 0x2c3c00, 0xe99a00, 0x9ccc00, 0x766000, 0x5d2200, 0xba600,
    0xa6ae00, 0x2a400, 0xb4aa00, 0x26ac00, 0xfcba00, 0xb68c00, 0x22e000, 0xf42200,
    0xa75108, 0x8b8001, 0xe91a02, 0x2c2e04, 0x585c08, 0xb0b810, 0x9f6a20, 0xc0ce40,
    0x7f8680]
  | cd => [0x0, 0xdcea00, 0x9b2400, 0x14b800, 0xf59a00, 0xc9c400, 0xb17800, 0x400000,
    0x5cea00, 0x653e00, 0x169600, 0xf1c600, 0xc17c00, 0xa00800, 0x62e000, 0x192a00,
    0x8b8001, 0xe91a02, 0x2c2e04, 0x585c08, 0xb0b810, 0x9f6a20, 0xc0ce40, 0x7f8680,
    0xff0d00]

def pairCode (s : Op) (u : Word) : BitVec 25 :=
  localTag (pairframe s u) ++ crc 0x10117 (pairframe s u)

theorem pairCode_add (s : Op) : Additive (fun u => mul (pairInv s) (pairCode s u)) := by
  intro u v
  simp only [pairCode, pairframe_xor, localTag_binary _ _, crc_binary _ _ _,
    ← BitVec.xor_append, mul_add _ _ _]

theorem mul_zero_input {m n : Nat} (cs : List (BitVec n)) : mul cs (0#m) = 0#n := by
  simpa [BitVec.xor_self] using mul_add (m := m) cs 0#m 0#m

theorem pair_left (s : Op) (hs : s ≠ keep) : ∀ u, mul (pairInv s) (pairCode s u) = u := by
  cases s
  · exact absurd rfl hs
  all_goals exact columns (pairCode_add _) (fun _ _ => rfl) (by decide +kernel)

theorem local_detects : Detects 0x10117 localTag := by
  intro x s hne hc ht
  have hs : s ≠ keep := by rintro rfl; exact hne rfl
  obtain ⟨u,hu⟩ := diff x s
  have h0 : crc 0x10117 (pairframe s u) = 0 := by
    rw [← hu, crc_binary, hc, BitVec.xor_self]; rfl
  have h1 : localTag (pairframe s u) = 0 := by
    rw [← hu, localTag_binary, ht, BitVec.xor_self]; rfl
  have e := pair_left s hs u
  simp only [pairCode, h0, h1] at e
  have z : u = 0 := by rw [← e]; exact mul_zero_input _
  subst z
  rw [pairframe_zero] at hu
  exact hne ((dx_zero _ _).mp hu)

theorem local_minimum (k : Nat) :
    (∃ f : Fin 4 → Word → BitVec k, Detects 0x10117 (LaneXor f)) ↔ 9 ≤ k := by
  constructor
  · rintro ⟨f,h⟩; exact local_lower k f h
  · intro hk
    refine ⟨fun i w => (mul (laneCols i) w).setWidth k, ?_⟩
    intro x s hne hc he
    apply local_detects x s hne hc
    have widen (y : Message) : LaneXor (fun i w => (mul (laneCols i) w).setWidth k) y =
        (localTag y).setWidth k := by
      simp only [LaneXor, localTag, BitVec.setWidth_xor]
    rw [widen, widen] at he
    apply BitVec.eq_of_toNat_eq
    have e := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth] at e
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hk)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hk))] at e

#print axioms detect_minimum
#print axioms detect_bits
#print axioms local_lower
#print axioms local_detects
#print axioms local_minimum
end Swap
