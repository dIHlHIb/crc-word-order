import Second
import Detect
/- Copyright 2026 dIHlHIb. MIT.
   Recovering four lanes after an arbitrary reordering with a binary-linear
   tag beside the kept CRC 0x10117: exactly 57 bits. -/
namespace Swap

-- Recovery from any reordering: two sources that can be rearranged into the
-- same observation and agree on the trusted fields are equal.
def RecoversAll {β : Type} (field : Message → β) : Prop :=
  ∀ x y z : Message, (lanes x).Perm (lanes z) → (lanes y).Perm (lanes z) →
    field x = field y → x = y

def LinearAll (g n : Nat) := ∃ t : Message → BitVec n, Binary t ∧ RecoversAll (joint g t)

def cut (p : BitVec 72) (k : Nat) : Word := p.extractLsb' (24*k) 24
def pack3 (a b c : Word) : BitVec 72 := c ++ (b ++ a)

theorem cut_app (a b c : Word) :
    cut (pack3 a b c) 0 = a ∧ cut (pack3 a b c) 1 = b ∧ cut (pack3 a b c) 2 = c := by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [cut, pack3, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] <;>
    rw [BitVec.getLsbD_append]
  · rw [if_pos (by omega), BitVec.getLsbD_append, if_pos (by omega)]; congr 1; omega
  · rw [if_pos (by omega), BitVec.getLsbD_append, if_neg (by omega)]; congr 1; omega
  · rw [if_neg (by omega)]; congr 1; omega

theorem rebuild (p : BitVec 72) : pack3 (cut p 0) (cut p 1) (cut p 2) = p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [cut, pack3]
  rw [BitVec.getLsbD_append]
  by_cases h1 : i < 48
  · rw [if_pos (by omega), BitVec.getLsbD_append]
    by_cases h2 : i < 24
    · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
    · rw [if_neg h2, BitVec.getLsbD_extractLsb']; simp [show i - 24 < 24 by omega]; congr 1; omega
  · rw [if_neg (by omega), BitVec.getLsbD_extractLsb']; simp [show i - 48 < 24 by omega]; congr 1; omega

-- The 72-dimensional space of frames whose four lanes XOR to zero.
def zs (p : BitVec 72) : Message := ⟨cut p 0, cut p 1, cut p 2, cut p 0 ^^^ cut p 1 ^^^ cut p 2⟩

theorem zs_xor (p q : BitVec 72) : zs (p ^^^ q) = dx (zs p) (zs q) := by
  simp only [zs, cut, dx, BitVec.extractLsb'_xor, Frame.mk.injEq, true_and]
  ac_rfl

-- Every such frame is the difference of a frame and its rotation by one lane.
theorem rotate (p : BitVec 72) :
    ∃ x y : Message, (lanes y).Perm (lanes x) ∧ dx x y = zs p := by
  let a := cut p 0
  let b := a ^^^ cut p 1
  let c := b ^^^ cut p 2
  refine ⟨⟨0#24,a,b,c⟩, ⟨a,b,c,0#24⟩, ?_, ?_⟩
  · exact List.perm_append_comm (l₁ := [a,b,c]) (l₂ := [0#24])
  · simp only [dx, zs, a, b, c, Frame.mk.injEq, BitVec.zero_xor, BitVec.xor_zero]
    refine ⟨trivial, cancel _ _, ?_, trivial⟩
    ac_nf; simp only [cancel]

def xorAll (l : List Word) : Word := l.foldr (· ^^^ ·) 0#24

theorem perm_xor {l l' : List Word} (h : l.Perm l') : xorAll l = xorAll l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [xorAll, List.foldr] at *; rw [ih]
  | swap a b l => simp only [xorAll, List.foldr]; exact exchange _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Lower bound -/

-- The old CRC of a zero-sum frame is a multiple of x + 1: dropping its lowest
-- bit and restoring it from the parity of the others loses nothing.
def packCols : List (BitVec 15) :=
  [0x0, 0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000]
def unpackCols : List Residue :=
  [0x3, 0x5, 0x9, 0x11, 0x21, 0x41, 0x81, 0x101, 0x201, 0x401, 0x801, 0x1001, 0x2001, 0x4001, 0x8001]

theorem crc_zs_add : Additive (fun p => crc 0x10117 (zs p)) := by
  intro p q; dsimp only; rw [zs_xor]; exact crc_binary _ _ _

theorem parity : ∀ p, mul unpackCols (mul packCols (crc 0x10117 (zs p))) = crc 0x10117 (zs p) :=
  columns (f := fun p => mul unpackCols (mul packCols (crc 0x10117 (zs p))))
    (g := fun p => crc 0x10117 (zs p))
    (by intro p q; simp only [crc_zs_add p q, mul_add _ _ _])
    crc_zs_add (by decide +kernel)

theorem reorder_lower (n : Nat) (ok : LinearAll 0x10117 n) : 57 ≤ n := by
  obtain ⟨t,ht,hr⟩ := ok
  have hj := joint_binary 0x10117 ht
  have kill (p : BitVec 72) (hz : joint 0x10117 t (zs p) = 0) : p = 0 := by
    obtain ⟨x,y,hp,hd⟩ := rotate p
    have e : joint 0x10117 t x = joint 0x10117 t y := by
      have h := hj x y
      rw [hd, hz] at h
      exact BitVec.xor_eq_zero_iff.mp h.symm
    have hxy := hr x y x (List.Perm.refl _) hp e
    subst hxy
    have z : zs p = ⟨0,0,0,0⟩ := by rw [← hd]; exact (dx_zero _ _).mpr rfl
    simp only [zs, Frame.mk.injEq] at z
    rw [← rebuild p, z.1, z.2.1, z.2.2.1]; rfl
  let code (p : BitVec 72) : BitVec (n + 15) := t (zs p) ++ mul packCols (crc 0x10117 (zs p))
  have inj (p q : BitVec 72) (e : code p = code q) : p = q := by
    obtain ⟨et,ec⟩ := (append_eq _ _ _ _).mp e
    have ec' := congrArg (mul unpackCols) ec
    rw [parity, parity] at ec'
    have hz : joint 0x10117 t (zs (p ^^^ q)) = 0 := by
      rw [zs_xor, hj, joint, joint, et, ec', BitVec.xor_self]; rfl
    exact BitVec.xor_eq_zero_iff.mp (kill _ hz)
  have h : 2^72 ≤ 2^(n+15) := by
    apply capacity (fun i => (code (BitVec.ofFin i)).toFin)
    intro i j he
    exact congrArg BitVec.toFin (inj _ _ (BitVec.toFin_inj.mp he))
  apply Nat.le_of_not_lt
  intro h'
  have := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show n+15 ≤ 71 by omega)
  omega

/-! ## Upper bound: a second CRC x^57 + x + 1 -/

def extra57 : Nat := 2^57 + 3

def reorderInv : List (BitVec 72) := [0x0, 0xba10d3e000d3e000, 0xcf278a3a008a3a00, 0x2549398e00398e00, 0xf082a0fc00a0fc00, 0x5a036c02006c0200,
    0xe160be4000be400, 0xa63cc42800c42800, 0xf77fa5aa00a5aa00, 0x55f966ae0066ae00, 0x11e21ebc001ebc00, 0x99d4ee9800ee9800,
    0x88aff0ca00f0ca00, 0xaa59cc6e00cc6e00, 0xefb5b52600b52600, 0x646d47b60047b600, 0xff5d9074d9ffc3b525, 0xffba3717a9ff79704b,
    0xff746f2f53fff2e096, 0xffe9c9a0bdff1bdb2d, 0xffd392417bff37b65b, 0xffa72582f7ff6f6cb6, 0xff4e4a05efffded96d, 0xff9d83f5c5ff43a8db,
    0xff3b06eb8bff8751b7, 0xff771a290dfff0b96e, 0xffef23ac01ff1f68dd, 0xffde465803ff3ed1bb, 0xffbc8db007ff7da376, 0xff791a600ffffb46ed,
    0xfff3233e05ff0897db, 0xffe6477c0bff112fb6, 0xffcc8ff817ff225f6c, 0xff991ef02fff44bed9, 0xff323ce05fff897db3, 0xff656e3ea5ffece166,
    0xffcbcb8351ff27d8cd, 0xff979606a3ff4fb19b, 0xff2f2d0d47ff9f6336, 0xff5f4de495ffc0dc6d, 0xffbf8c3731ff7fa2da, 0xff7f196e63ffff45b4,
    0xffff2522ddff009169, 0xfffe4b45bbff0122d2, 0xfffc978b77ff0245a4, 0xfff92e16efff048b49, 0xfff25d2ddfff091692, 0xffe4bb5bbfff122d24,
    0xffc977b77fff245a48, 0xff92ee6effff48b491, 0xff25ddddffff916922, 0xff4aac45e5ffdcc844, 0xff944f75d1ff478a89, 0xff289feba3ff8f1512,
    0xff5028295dffe03024, 0xffa147aca1ff3e7a49, 0xff428e5943ff7cf493, 0xfe851db287fff9e926, 0xfc0b2c9b15ff0dc84c, 0xf81658362bff1b9099,
    0xf02cb16c57ff372132, 0xe05963d8afff6e4264, 0xc0b2c6b15fffdc84c9, 0x80649a9ca5ff471392, 0xc934394bff8e2725, 0x937e8c8dfee2544b,
    0x27ebe701fc3ab296, 0x4fd7ce03f875652d, 0x9faf9c07f0eaca5b, 0x3e49c615e02b8eb6, 0x7c938c2bc0571d6d, 0xf927185780ae3adb,
    0xf358ceb500a26fb7]

theorem reorder_add :
    Additive (fun p => mul reorderInv (joint 0x10117 (second 57 extra57) (zs p))) := by
  intro p q
  simp only [zs_xor, joint_binary 0x10117 (second_binary 57 extra57) _ _, mul_add _ _ _]

theorem reorder_left : ∀ p, mul reorderInv (joint 0x10117 (second 57 extra57) (zs p)) = p :=
  columns reorder_add (fun _ _ => rfl) (by decide +kernel)

theorem zero_sum (x y : Message) (h : xorAll (lanes x) = xorAll (lanes y)) :
    (dx x y).d = (dx x y).a ^^^ (dx x y).b ^^^ (dx x y).c := by
  apply BitVec.xor_eq_zero_iff.mp
  simp only [xorAll, lanes, List.foldr, BitVec.xor_zero] at h
  calc (dx x y).d ^^^ ((dx x y).a ^^^ (dx x y).b ^^^ (dx x y).c)
      = (x.a ^^^ (x.b ^^^ (x.c ^^^ x.d))) ^^^ (y.a ^^^ (y.b ^^^ (y.c ^^^ y.d))) := by
        simp only [dx]; ac_rfl
    _ = 0 := by rw [h, BitVec.xor_self]; rfl

theorem reorder_upper : RecoversAll (joint 0x10117 (second 57 extra57)) := by
  intro x y z hx hy e
  have dz := zero_sum x y (perm_xor (hx.trans hy.symm))
  obtain ⟨c0,c1,c2⟩ := cut_app (dx x y).a (dx x y).b (dx x y).c
  have hp : zs (pack3 (dx x y).a (dx x y).b (dx x y).c) = dx x y := by
    simp only [zs, c0, c1, c2, ← dz]
  have j0 : joint 0x10117 (second 57 extra57) (zs (pack3 (dx x y).a (dx x y).b (dx x y).c)) = 0 := by
    rw [hp, joint_binary 0x10117 (second_binary 57 extra57), e, BitVec.xor_self]; rfl
  have p0 := reorder_left (pack3 (dx x y).a (dx x y).b (dx x y).c)
  rw [j0] at p0
  have p1 : pack3 (dx x y).a (dx x y).b (dx x y).c = 0#72 := p0.symm.trans (mul_zero_input _)
  rw [p1] at hp
  apply (dx_zero _ _).mp
  rw [← hp]; rfl

theorem reorder_minimum (n : Nat) : LinearAll 0x10117 n ↔ 57 ≤ n := by
  constructor
  · exact reorder_lower n
  · intro hn
    refine ⟨fun x => (second 57 extra57 x).setWidth n, ?_, ?_⟩
    · intro x y; simp only [second_binary 57 extra57 x y, BitVec.setWidth_xor]
    · intro x y z hx hy e
      apply reorder_upper x y z hx hy
      obtain ⟨et,ec⟩ := (append_eq _ _ _ _).mp e
      have et' := congrArg BitVec.toNat et
      simp only [BitVec.toNat_setWidth] at et'
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hn)),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hn))] at et'
      simp only [joint]
      rw [BitVec.eq_of_toNat_eq et', ec]

#print axioms reorder_lower
#print axioms reorder_upper
#print axioms reorder_minimum
end Swap
