import Check
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

-- For an additional generator h of degree b ≥ 24 the initial word
-- already fits. Multiply by x and cancel the leading term as needed.
def advance (b h : Nat) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a =>
    let w := a <<< 1
    advance b h n (if w.testBit b then w ^^^ h else w)

def second (b h : Nat) (x : Message) : BitVec b := BitVec.ofNat b
  (advance b h (b+72) x.a.toNat ^^^ advance b h (b+48) x.b.toNat ^^^
   advance b h (b+24) x.c.toNat ^^^ advance b h b x.d.toNat)

theorem advance_xor (b h n a c : Nat) :
    advance b h n (a ^^^ c) = advance b h n a ^^^ advance b h n c := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    simp only [advance,Nat.shiftLeft_xor_distrib,Nat.testBit_xor]
    rw [← ih]
    congr 1
    cases (a <<< 1).testBit b <;> cases (c <<< 1).testBit b <;> simp [Nat.xor_assoc]
    · rw [Nat.xor_comm h]
    · rw [← Nat.xor_assoc h, Nat.xor_comm h, Nat.xor_assoc]
      simp

theorem second_binary (b h : Nat) : Binary (second b h) := by
  intro x y
  simp only [second,dx,BitVec.toNat_xor,advance_xor,BitVec.ofNat_xor,
    BitVec.xor_assoc,BitVec.xor_comm,exchange]

theorem certified (g b h : Nat) (inv : Space → List Input)
    (hc : ∀ i, leftCheck (joint g (second b h)) i (inv i) = true) :
    Recovers (joint g (second b h)) := by
  have hb := joint_binary g (second_binary b h)
  exact (seven _ hb).mpr (left_correct hb inv hc)

-- Check a left inverse to compression on the 48 columns. In particular
-- every image vector, including every sum of columns, is restored.
theorem compressed (g n r : Nat) (pack : List (BitVec r)) (unpack : List Residue)
    (hc : agree (fun x => mul unpack (mul pack (restrict (crc g) .ac_bd x)))
             (restrict (crc g) .ac_bd) = true)
    (ok : Feasible g n) : 48 ≤ n + r := by
  have ha := restrict_add (crc_binary g) .ac_bd
  apply lower_rank _ ok (mul pack) (mul unpack)
  exact columns (f := fun x => mul unpack (mul pack (restrict (crc g) .ac_bd x)))
    (by intro x y; dsimp; rw [ha, mul_add pack _ _, mul_add unpack _ _]) ha hc

def Optimal (g n : Nat) := Feasible g n ∧ ∀ b, Feasible g b → n ≤ b

-- Split a kernel calculation at fixed column boundaries.
def block {n : Nat} (f g : Input → BitVec n) (s : Nat) :=
  ((List.range 12).map (s + ·)).all fun k =>
    decide (f (BitVec.ofNat 48 (2^k)) = g (BitVec.ofNat 48 (2^k)))

theorem blocks {n : Nat} (f g : Input → BitVec n)
    (h0 : block f g 0 = true) (h1 : block f g 12 = true)
    (h2 : block f g 24 = true) (h3 : block f g 36 = true) : agree f g = true := by
  have h : List.range 48 = (List.range 12).map (0 + ·) ++ (List.range 12).map (12 + ·)
       ++ (List.range 12).map (24 + ·) ++ (List.range 12).map (36 + ·) := by decide +kernel
  unfold agree
  rw [h, List.all_append, List.all_append, List.all_append]
  change (((block f g 0 && block f g 12) && block f g 24) && block f g 36) = true
  rw [h0,h1,h2,h3]; rfl

#print axioms certified
#print axioms compressed
end Swap
