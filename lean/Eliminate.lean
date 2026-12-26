import Second
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

-- Project a column along a pivot. Self-elimination and a nonzero
-- pivot are checked explicitly. No theorem about log2 is required.
def kill {n : Nat} (a x : BitVec n) :=
  if x.getLsbD a.toNat.log2 then x ^^^ a else x

theorem kill_add {n : Nat} (a : BitVec n) : Additive (kill a) := by
  intro x y
  simp only [kill, BitVec.getLsbD_xor]
  cases x.getLsbD a.toNat.log2 <;> cases y.getLsbD a.toNat.log2 <;>
    simp [BitVec.xor_assoc,BitVec.xor_comm,exchange,cancel]

def unit (i : Nat) : Input := BitVec.ofNat 48 (2^i)

-- Pivot on the highest remaining input column. The recursive map
-- clears this pivot from each subsequent column on demand.
def independent {n : Nat} : Nat → (Input → BitVec n) → Bool
  | 0, _ => true
  | i+1, f =>
    let a := f (unit i)
    (a != 0) && (kill a a == 0) && independent i (fun x => kill a (f x))

theorem additive_zero {m n : Nat} (f : BitVec m → BitVec n) (h : Additive f) :
    f 0#m = 0#n := by simpa using (h 0 0).trans BitVec.xor_self

theorem no_kernel {n : Nat} (k : Nat) (f : Input → BitVec n) (h : Additive f)
    (ok : independent k f = true) (x : Nat) (hx : x < 2^k)
    (hz : f (BitVec.ofNat 48 x) = 0#n) : x = 0 := by
  induction k generalizing f x with
  | zero => simp at hx; exact hx
  | succ k ih =>
    simp only [independent,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨⟨ne,hkill⟩,rest⟩ := ok
    let a := f (unit k)
    let g (z : Input) := kill a (f z)
    have hg : Additive g := by
      intro u v; unfold g; rw [h,kill_add _ _ _]
    have gz : g (BitVec.ofNat 48 x) = 0#n := by
      unfold g; rw [hz]; exact additive_zero _ (kill_add a)
    by_cases lo : x < 2^k
    · exact ih g hg rest x lo gz
    rw [Nat.pow_succ] at hx
    have small : x-2^k < 2^k := by omega
    have he : BitVec.ofNat 48 x = unit k ^^^ BitVec.ofNat 48 (x-2^k) := by
      rw [unit,← BitVec.ofNat_xor,← split_bit _ _ small,Nat.add_sub_of_le (by omega)]
    have ga : g (unit k) = 0#n := hkill
    rw [he,hg,ga,BitVec.zero_xor] at gz
    have eq := ih g hg rest _ small gz
    have e : x = 2^k := by omega
    exact False.elim (ne (by subst x; simpa [unit] using hz))

theorem injective {n : Nat} (f : Input → BitVec n) (h : Additive f)
    (ok : independent 48 f = true) (x y : Input) (e : f x = f y) : x = y := by
  have hz : f (BitVec.ofNat 48 (x ^^^ y).toNat) = 0#n := by
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,h _ _,e,BitVec.xor_self]
  have hn := no_kernel _ _ h ok _ (x ^^^ y).isLt hz
  exact BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq hn)

def spaces := [Space.abc,.abd,.acd,.bcd,.ab_cd,.ac_bd,.ad_bc]

-- On the basis inputs, lanes are zero or single-bit words. Store
-- those values once per generator, with an exact fallback off the list.
def lookup {α : Type} (f : Word → α) : List (Word × α) → Word → α
  | [], x => f x
  | (w,v)::ws, x => if x = w then v else lookup f ws x

theorem lookup_eq {α : Type} (f : Word → α) (l : List Word) (x : Word) :
    lookup f (l.map fun w => (w,f w)) x = f x := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,lookup,ih]
    split
    · subst x; rfl
    · rfl

def keys : List Word := 0 :: (List.range 24).map (fun i => BitVec.ofNat 24 (2^i))

def lane (g b h n : Nat) (w : Word) : Nat × Residue :=
  (advance b h (b+n) w.toNat, shift g (16+n) (remainder g w))

abbrev Store := List (Word × (Nat × Residue))
def prepare (g b h : Nat) : Frame Store :=
  lift (fun n => keys.map (fun w => (w,lane g b h n w))) ⟨72,48,24,0⟩

def cached (g b h : Nat) (t : Frame Store) (x : Message) : BitVec (b+16) :=
  let a := lookup (lane g b h 72) t.a x.a
  let c := lookup (lane g b h 48) t.b x.b
  let d := lookup (lane g b h 24) t.c x.c
  let e := lookup (lane g b h 0) t.d x.d
  BitVec.ofNat b (a.1 ^^^ c.1 ^^^ d.1 ^^^ e.1) ++ (a.2 ^^^ c.2 ^^^ d.2 ^^^ e.2)

set_option maxHeartbeats 500000 in
theorem cached_eq (g b h : Nat) :
    cached g b h (prepare g b h) = joint g (second b h) := by
  funext x
  simp only [cached,prepare,lift]
  rw [lookup_eq (lane g b h 72),lookup_eq (lane g b h 48),
      lookup_eq (lane g b h 24),lookup_eq (lane g b h 0)]
  rfl

def test (g b h : Nat) :=
  let t := prepare g b h
  spaces.all (fun i => independent 48 (restrict (cached g b h t) i))

theorem test_correct {g b h : Nat} (ok : test g b h = true) :
    Recovers (joint g (second b h)) := by
  simp only [test,cached_eq] at ok
  have lin := joint_binary g (second_binary b h)
  apply (seven _ lin).mpr
  intro i u v u' v' e
  have hi : i ∈ spaces := by cases i <;> simp [spaces]
  have eq := injective _ (restrict_add lin i) (List.all_eq_true.mp ok _ hi) (v++u) (v'++u')
    (by simp only [restrict,(halves u v).1,(halves u v).2,(halves u' v').1,(halves u' v').2,e])
  exact And.symm ((append_eq _ _ _ _).mp eq)

#print axioms test_correct
end Swap
