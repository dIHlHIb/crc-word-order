import Minimum
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap
open Op

abbrev Message := Frame Word
def dx (x y : Message) : Message :=
  ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩

theorem dx_zero (x y : Message) : dx x y = ⟨0,0,0,0⟩ ↔ x = y := by
  cases x; cases y; simp [dx]

inductive Space where
  | abc | abd | acd | bcd | ab_cd | ac_bd | ad_bc
open Space

-- Two independent edges, in the order of the note.
def embed (u v : Word) : Space → Message
  | abc => ⟨u ^^^ v,u,v,0⟩
  | abd => ⟨u ^^^ v,u,0,v⟩
  | acd => ⟨u ^^^ v,0,u,v⟩
  | bcd => ⟨0,u ^^^ v,u,v⟩
  | ab_cd => ⟨u,u,v,v⟩
  | ac_bd => ⟨u,v,u,v⟩
  | ad_bc => ⟨u,v,v,u⟩

theorem realize (u v : Word) (i : Space) :
    ∃ z s t, dx (act z s) (act z t) = embed u v i := by
  cases i
  · exact ⟨⟨0,u,v,0⟩,ab,ac, by simp [dx,act,embed]⟩
  · exact ⟨⟨0,u,0,v⟩,ab,ad, by simp [dx,act,embed]⟩
  · exact ⟨⟨0,0,u,v⟩,ac,ad, by simp [dx,act,embed]⟩
  · exact ⟨⟨0,0,u,v⟩,bc,bd, by simp [dx,act,embed]⟩
  · exact ⟨⟨0,u,0,v⟩,ab,cd, by simp [dx,act,embed]⟩
  · exact ⟨⟨0,0,u,v⟩,ac,bd, by simp [dx,act,embed]⟩
  · exact ⟨⟨0,0,v,u⟩,ad,bc, by simp [dx,act,embed]⟩

theorem rearrange {n : Nat} (a b c d : BitVec n) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b, BitVec.xor_comm b c,
    BitVec.xor_assoc c, BitVec.xor_assoc]

theorem exchange {n : Nat} (a b c : BitVec n) :
    a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem cancel {n : Nat} (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

set_option maxHeartbeats 1500000 in
theorem cover (z : Message) (s t : Op) :
    ∃ i u v, dx (act z s) (act z t) = embed u v i := by
  let w := dx (act z s) (act z t)
  cases s <;> cases t
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨ab_cd, w.a, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨ac_bd, w.a, w.b, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨ad_bc, w.a, w.b, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨ad_bc, w.a, w.b, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abc, w.b, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨bcd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨bcd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨ac_bd, w.a, w.b, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨bcd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨abd, w.b, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨bcd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨ab_cd, w.a, w.c, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨bcd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨bcd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩
  · exact ⟨acd, w.c, w.d, by simp [w,dx,act,embed, BitVec.xor_assoc, BitVec.xor_comm, exchange, cancel]⟩

variable {n : Nat}
def Binary (f : Message → BitVec n) := ∀ x y, f (dx x y) = f x ^^^ f y

-- On each of seven copies of 48 bits the joint field has to be injective.
def Pass (f : Message → BitVec n) :=
  ∀ (i : Space) (u v u' v' : Word),
    f (embed u v i) = f (embed u' v' i) → u = u' ∧ v = v'

theorem embed_xor (i : Space) (u v u' v' : Word) :
    dx (embed u v i) (embed u' v' i) = embed (u ^^^ u') (v ^^^ v') i := by
  cases i <;> simp [dx,embed,rearrange u v u' v']

theorem embed_zero (i : Space) : embed 0 0 i = ⟨0,0,0,0⟩ := by cases i <;> rfl

theorem binary_zero (f : Message → BitVec n) (hf : Binary f) : f ⟨0,0,0,0⟩ = 0 := by
  exact (hf ⟨0,0,0,0⟩ ⟨0,0,0,0⟩).trans BitVec.xor_self

theorem seven (f : Message → BitVec n) (hf : Binary f) :
    Recovers f ↔ Pass f := by
  rw [recovery_iff]
  constructor
  · intro h i u v u' v' eq
    obtain ⟨z,s,t,he⟩ := realize (u ^^^ u') (v ^^^ v') i
    rw [← embed_xor] at he
    have hz := congrArg f he
    rw [hf, hf, eq, BitVec.xor_self, BitVec.xor_eq_zero_iff] at hz
    rw [h _ _ _ hz] at he
    have hh := (dx_zero _ _).mp (he.symm.trans ((dx_zero _ _).mpr rfl))
    cases i <;> simp [embed] at hh <;> first | exact hh | exact hh.2 | exact ⟨hh.1, hh.2.1⟩
  · intro h z s t eq
    obtain ⟨i,u,v,he⟩ := cover z s t
    have hh : f (embed u v i) = f (embed 0 0 i) := by
      rw [← he, hf, eq, BitVec.xor_self, embed_zero, binary_zero f hf]; rfl
    obtain ⟨rfl,rfl⟩ := h _ _ _ _ _ hh
    exact (dx_zero _ _).mp (he.trans (embed_zero i))

theorem strip_xor (g n a b : Nat) :
    strip g n (a ^^^ b) = strip g n a ^^^ strip g n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [strip,Nat.testBit_xor]
    rw [← ih]
    congr 1
    cases a.testBit (16+n) <;> cases b.testBit (16+n) <;> simp [Nat.xor_assoc]
    · rw [Nat.xor_comm (g * _) b]
    · rw [← Nat.xor_assoc (g * _), Nat.xor_comm (g * _) b, Nat.xor_assoc b]
      simp

theorem shift_xor (g n : Nat) (a b : Residue) :
    shift g n (a ^^^ b) = shift g n a ^^^ shift g n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have h (x y : Nat) : (x ^^^ y) * 2 = x * 2 ^^^ y * 2 := by
      simpa [Nat.shiftLeft_eq] using (Nat.shiftLeft_xor_distrib (i := 1) (a := x) (b := y))
    simp only [shift, BitVec.toNat_xor, h, strip_xor, BitVec.ofNat_xor, ih]

theorem crc_binary (g : Nat) : Binary (crc g) := by
  intro x y
  simp only [crc, dx, remainder, BitVec.toNat_xor, strip_xor, BitVec.ofNat_xor, shift_xor]
  simp only [BitVec.xor_assoc, BitVec.xor_comm, exchange]

#print axioms seven
#print axioms crc_binary
end Swap
