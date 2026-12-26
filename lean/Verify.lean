import Gcd
import Eliminate
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

-- Multiply h by the low n coefficients of m.
def times (h m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if m.testBit n then times h m n ^^^ (h <<< n) else times h m n

theorem divides_times (h m n : Nat) : Divides h (times h m n) := by
  refine ⟨n,?_⟩
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [times]
    split
    · exact .take ih
    · exact .skip ih

-- A certificate contains a second generator, a common factor, and
-- the two quotients. Only a LOWER bound on the gcd degree is needed.
structure Witness where
  extra : Nat
  factor : Nat
  quotient : Nat
  other : Nat

def verify (g : Nat) (r : Witness) :=
  let b := r.extra.log2
  let d := b-32
  decide (32 ≤ b ∧ b ≤ 48 ∧ 2^b ≤ r.extra ∧ r.extra < 2^(b+1) ∧ r.extra%2 = 1 ∧
    2^d ≤ r.factor ∧ r.factor < 2^(d+1) ∧
    times r.factor r.quotient 17 = g ∧ times r.factor r.other 49 = (2^48 ^^^ 1)) &&
  test g b r.extra

def Sharp (g : Nat) :=
  Optimal g (32 + gcdDegree g) ∧
    ∃ h, Monic h (32 + gcdDegree g) ∧ h % 2 = 1 ∧
      Recovers (joint g (second (32 + gcdDegree g) h))

theorem verify_correct (g : Nat) (hg : Generator g) (r : Witness) (h : verify g r = true) :
    Sharp g := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨lo,_,h1,h2,odd,a,b,c,d⟩,check⟩ := h
  have hc : Common g (r.extra.log2-32) :=
    ⟨r.factor,⟨a,b⟩,c ▸ divides_times _ _ _,d ▸ divides_times _ _ _⟩
  have hle := (gcd_spec _ hg).2 _ hc
  have hw := test_correct check
  have hf : Feasible g r.extra.log2 := ⟨second _ _,second_binary _ _,hw⟩
  have hb := gcd_lower _ _ hg hf
  have e : 32 + gcdDegree g = r.extra.log2 := by omega
  refine ⟨⟨by rw [e]; exact hf, fun n ok => gcd_lower _ _ hg ok⟩,?_⟩
  rw [e]
  exact ⟨r.extra,⟨h1,h2⟩,odd,hw⟩

-- Rows are in increasing order of the original odd generator.
def gen (i : Nat) := 65537 + 2*i

def parse (s : String) : Witness :=
  match s.splitOn " " with
  | [h,f,q,t] => ⟨h.toNat?.getD 0,f.toNat?.getD 0,q.toNat?.getD 0,t.toNat?.getD 0⟩
  | _ => ⟨0,0,0,0⟩

def loop : Nat → List String → Bool
  | _, [] => true
  | i, r::rs => verify (gen i) (parse r) && loop (i+1) rs

def checkRows (start stop : Nat) (data : String) :=
  let rows := data.splitOn "\n"
  (start + rows.length == stop) && loop start rows

def Covered (start stop : Nat) := ∀ i, start ≤ i → i < stop → Generator (gen i) → Sharp (gen i)

theorem rows_correct (start stop : Nat) (data : String) (ok : checkRows start stop data = true) :
    Covered start stop := by
  simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at ok
  generalize data.splitOn "\n" = rows at ok
  induction rows generalizing start with
  | nil =>
    intro i l u
    simp at ok
    omega
  | cons r rs ih =>
    simp only [List.length_cons,loop,Bool.and_eq_true] at ok
    intro i l u hg
    by_cases he : start = i
    · subst i
      exact verify_correct _ hg _ ok.2.1
    · exact ih (start+1) ⟨by omega,ok.2.2⟩ i (by omega) u hg

theorem join {a b c : Nat} (l : Covered a b) (r : Covered b c) : Covered a c := by
  intro i lo hi
  by_cases e : i < b
  · exact l i lo e
  · exact r i (by omega) hi

theorem full (h : Covered 0 32768) (g : Nat) (hg : Generator g) : Sharp g := by
  have eq : gen ((g-65537)/2) = g := by unfold gen; unfold Generator at hg; omega
  have fine : (g-65537)/2 < 32768 := by unfold Generator at hg; omega
  rw [← eq]
  exact h _ (Nat.zero_le _) fine (by rw [eq]; exact hg)

#print axioms verify_correct
#print axioms rows_correct
#print axioms full
end Swap
