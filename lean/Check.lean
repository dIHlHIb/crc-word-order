import Spaces
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap
variable {n m r : Nat}

-- Linear maps are determined by their columns.
def Additive (f : BitVec m → BitVec n) :=
  ∀ x y, f (x ^^^ y) = f x ^^^ f y

theorem split_bit (k x : Nat) (hx : x < 2^k) : 2^k + x = 2^k ^^^ x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy j k with h|h|h
  · simp [Nat.testBit_two_pow_add_gt h, Nat.ne_of_gt h]
  · subst j; simp [Nat.testBit_two_pow_add_eq]
  · have hl := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h
    rw [Nat.pow_succ] at hl
    simp [Nat.ne_of_lt h, Nat.testBit_lt_two_pow (show 2^k+x < 2^j by omega),
      Nat.testBit_lt_two_pow (show x < 2^j by omega)]

def agree (f g : BitVec m → BitVec n) :=
  (List.range m).all fun k => decide (f (BitVec.ofNat m (2^k)) = g (BitVec.ofNat m (2^k)))

theorem columns {f g : BitVec m → BitVec n} (hf : Additive f) (hg : Additive g)
    (check : agree f g = true) : ∀ x, f x = g x := by
  simp only [agree,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have step (k : Nat) (hk : k ≤ m) (x : Nat) (hx : x < 2^k) :
      f (BitVec.ofNat m x) = g (BitVec.ofNat m x) := by
    induction k generalizing x with
    | zero =>
      have zero : x = 0 := by simp at hx; omega
      subst x
      simpa using ((hf 0 0).trans BitVec.xor_self).trans ((hg 0 0).trans BitVec.xor_self).symm
    | succ k ih =>
      by_cases h : x < 2^k
      · exact ih (by omega) x h
      rw [Nat.pow_succ] at hx
      have hr : x - 2^k < 2^k := by omega
      have he : BitVec.ofNat m x = BitVec.ofNat m (2^k) ^^^ BitVec.ofNat m (x - 2^k) := by
        rw [← BitVec.ofNat_xor, ← split_bit _ _ hr, Nat.add_sub_of_le (by omega)]
      rw [he, hf, hg, check k hk, ih (by omega) _ hr]
  intro x
  simpa using step m (Nat.le_refl _) x.toNat x.isLt

-- Column 0 is the image of the least significant bit.
def mul (cs : List (BitVec n)) (x : BitVec m) : BitVec n :=
  match cs with
  | [] => 0
  | c::tail => (if x.getLsbD 0 then c else 0) ^^^ mul tail (x >>> 1)

theorem mul_add (cs : List (BitVec n)) : Additive (m := m) (mul cs) := by
  induction cs with
  | nil => intro x y; simp [mul]
  | cons c cs ih =>
    intro x y
    simp only [mul, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib, ih _ _]
    rw [rearrange (if x.getLsbD 0 then c else 0) (mul cs (x >>> 1))]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> simp

abbrev Input := BitVec 48
def lo (x : Input) := x.extractLsb' 0 24
def hi (x : Input) := x.extractLsb' 24 24

theorem join_halves (x : Input) : hi x ++ lo x = x := by
  unfold hi lo
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self (x := x)

theorem append_eq (x x' : BitVec n) (y y' : BitVec m) :
    (x ++ y) = (x' ++ y') ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · have e := congrArg (fun z => BitVec.extractLsb' m n z) h
      simpa [BitVec.extractLsb'_append_eq_of_le (Nat.le_refl m)] using e
    · have e := congrArg (fun z => BitVec.setWidth m z) h
      simpa [BitVec.setWidth_append] using e
  · rintro ⟨rfl,rfl⟩; rfl

theorem halves (u v : Word) : hi (v ++ u) = v ∧ lo (v ++ u) = u :=
  (append_eq _ _ _ _).mp (join_halves (v ++ u))

def restrict (f : Message → BitVec n) (i : Space) (x : Input) := f (embed (lo x) (hi x) i)

theorem restrict_add {f : Message → BitVec n} (hf : Binary f) (i : Space) :
    Additive (restrict f i) := by
  intro x y
  simp only [restrict,lo,hi,BitVec.extractLsb'_xor,← embed_xor,hf _ _]

def leftCheck (f : Message → BitVec n) (i : Space) (inv : List Input) :=
  agree (fun x => mul inv (restrict f i x)) id

theorem left_correct {f : Message → BitVec n} (hf : Binary f)
    (inv : Space → List Input) (cert : ∀ i, leftCheck f i (inv i) = true) : Pass f := by
  intro i u v u' v' he
  have h := columns (f := fun x => mul (inv i) (restrict f i x)) (g := id)
    (by intro x y; dsimp; rw [restrict_add hf i x y, mul_add _ _ _]) (fun _ _ => rfl) (cert i)
  have eq := h (v ++ u)
  have eq' := h (v' ++ u')
  simp only [restrict,(halves u v).1,(halves u v).2, he, id] at eq
  simp only [restrict,(halves u' v').1,(halves u' v').2,id] at eq'
  exact And.symm ((append_eq _ _ _ _).mp (eq.symm.trans eq'))

def joint (g : Nat) (t : Message → BitVec n) (x : Message) := t x ++ crc g x

theorem joint_binary (g : Nat) {t : Message → BitVec n} (ht : Binary t) :
    Binary (joint g t) := by
  intro x y; simp only [joint,ht _ _,crc_binary g _ _,BitVec.xor_append]

def Feasible (g n : Nat) := ∃ t : Message → BitVec n, Binary t ∧ Recovers (joint g t)

-- Any lossless compression of the old residues on the opposite-pair
-- space into r bits forces n + r ≥ 48.
theorem lower_rank (g : Nat) (ok : Feasible g n) (compress : Residue → BitVec r)
    (restore : BitVec r → Residue)
    (right : ∀ x, restore (compress (restrict (crc g) .ac_bd x)) = restrict (crc g) .ac_bd x) :
    48 ≤ n + r := by
  obtain ⟨t,ht,hh⟩ := ok
  have hp := (seven _ (joint_binary g ht)).mp hh
  let code (x : Input) := restrict t .ac_bd x ++ compress (restrict (crc g) .ac_bd x)
  have hinj (x y : Input) (he : code x = code y) : x = y := by
    obtain ⟨ht',hc⟩ := (append_eq _ _ _ _).mp he
    have h := congrArg restore hc
    rw [right,right] at h
    have e := hp .ac_bd (lo x) (hi x) (lo y) (hi y) ((append_eq _ _ _ _).mpr ⟨ht',h⟩)
    exact (join_halves x).symm.trans (by rw [e.1,e.2,join_halves])
  have h : 2^48 ≤ 2^(n+r) := by
    apply capacity (fun i => (code (BitVec.ofFin i)).toFin)
    intro i j he
    exact congrArg BitVec.toFin (hinj _ _ (BitVec.toFin_inj.mp he))
  apply Nat.le_of_not_lt
  intro h'
  have := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show n+r ≤ 47 by omega)
  omega

theorem at_least_32 (g : Nat) (ok : Feasible g n) : 32 ≤ n := by
  have := lower_rank g ok id id (fun _ => rfl)
  omega

#print axioms left_correct
#print axioms lower_rank
#print axioms at_least_32
end Swap
