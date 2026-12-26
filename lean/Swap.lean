import Std
/- Copyright 2026 dIHlHIb. MIT. -/
namespace Swap

structure Frame (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq

variable {α β : Type}

def lanes (x : Frame α) := [x.a, x.b, x.c, x.d]
def lift (f : α → β) (x : Frame α) : Frame β :=
  ⟨f x.a, f x.b, f x.c, f x.d⟩

inductive Op where
  | keep | ab | ac | ad | bc | bd | cd
open Op

def act (x : Frame α) : Op → Frame α
  | keep => x
  | ab => ⟨x.b,x.a,x.c,x.d⟩
  | ac => ⟨x.c,x.b,x.a,x.d⟩
  | ad => ⟨x.d,x.b,x.c,x.a⟩
  | bc => ⟨x.a,x.c,x.b,x.d⟩
  | bd => ⟨x.a,x.d,x.c,x.b⟩
  | cd => ⟨x.a,x.b,x.d,x.c⟩

theorem undo (x : Frame α) (s : Op) : act (act x s) s = x := by cases s <;> rfl

theorem lift_act (f : α → β) (x : Frame α) (s : Op) :
    lift f (act x s) = act (lift f x) s := by cases s <;> rfl

-- Each possible source is obtained by applying its own error to the observation.
def Recovers (field : Frame α → β) : Prop :=
  ∀ (x y : Frame α) (s t : Op), act x s = act y t → field x = field y → x = y

theorem recovery_iff (field : Frame α → β) : Recovers field ↔
    ∀ (z : Frame α) (s t : Op), field (act z s) = field (act z t) →
      act z s = act z t := by
  constructor
  · intro h z s t
    exact h _ _ s t (by rw [undo, undo])
  · intro h x y s t heq hf
    have h' := h (act x s) s t
    rwa [undo, heq, undo, imp_iff_right hf] at h'

theorem perm (x : Frame α) (s : Op) : (lanes (act x s)).Perm (lanes x) := by
  open List.Perm in
    cases s
    · exact List.Perm.refl _
    · exact swap _ _ _
    · exact (swap _ _ _).trans ((cons _ (swap _ _ _)).trans (swap _ _ _))
    · exact (swap _ _ _).trans ((cons _ (swap _ _ _)).trans
        ((cons _ (cons _ (swap _ _ _))).trans ((cons _ (swap _ _ _)).trans (swap _ _ _))))
    · exact cons _ (swap _ _ _)
    · exact cons _ ((swap _ _ _).trans ((cons _ (swap _ _ _)).trans (swap _ _ _)))
    · exact cons _ (cons _ (swap _ _ _))

theorem reflect (x y : Frame α) (f : α → β) (l : List α)
    (hx : (lanes x).Perm l) (hy : (lanes y).Perm l)
    (hi : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v)
    (he : lift f x = lift f y) : x = y := by
  cases x; cases y
  simp only [lift, Frame.mk.injEq] at he ⊢
  obtain ⟨ha,hb,hc,hd⟩ := he
  refine ⟨hi _ (hx.mem_iff.mp ?_) _ (hy.mem_iff.mp ?_) ha,
          hi _ (hx.mem_iff.mp ?_) _ (hy.mem_iff.mp ?_) hb,
          hi _ (hx.mem_iff.mp ?_) _ (hy.mem_iff.mp ?_) hc,
          hi _ (hx.mem_iff.mp ?_) _ (hy.mem_iff.mp ?_) hd⟩ <;> simp [lanes]

abbrev Word := BitVec 24

-- Count strictly smaller entries, with multiplicities.
def below (l : List Word) (u : Word) := l.filter (fun v => decide (v.toNat < u.toNat))

theorem shorter (l : List Word) (u : Word) (hu : u ∈ l) :
    (below l u).length < l.length := by
  have sub : (below l u).Sublist l := List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro he
  have h : u ∈ below l u := (sub.eq_of_length he).symm ▸ hu
  simp [below] at h

theorem strict (l : List Word) (u v : Word) (hu : u ∈ l) (hlt : u.toNat < v.toNat) :
    (below l u).length < (below l v).length := by
  have h : below (below l v) u = below l u := by
    unfold below
    rw [List.filter_filter]
    congr 1
    funext w
    by_cases hw : w.toNat < u.toNat
    · simp [hw, Nat.lt_trans hw hlt]
    · simp [hw]
  rw [← h]
  exact shorter _ _ (by simp [below, hu, hlt])

def rank (x : Frame Word) (u : Word) : Fin 4 :=
  ⟨(below (lanes x) u).length % 4, Nat.mod_lt _ (by decide)⟩

theorem rank_inj (x : Frame Word) :
    ∀ u ∈ lanes x, ∀ v ∈ lanes x, rank x u = rank x v → u = v := by
  intro u hu v hv e
  have h := congrArg Fin.val e
  have su := shorter _ _ hu
  have sv := shorter _ _ hv
  change (below (lanes x) u).length < 4 at su
  change (below (lanes x) v).length < 4 at sv
  simp only [rank, Nat.mod_eq_of_lt su, Nat.mod_eq_of_lt sv] at h
  apply BitVec.eq_of_toNat_eq
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun h' => Nat.ne_of_lt (strict _ _ _ hv h') h.symm))
    (Nat.le_of_not_lt (fun h' => Nat.ne_of_lt (strict _ _ _ hu h') h))

-- Base-four table in lexicographic order. Repeats use the order index.
-- For distinct lanes pair each even permutation with its left rotation.
def palette : List (Fin 12) :=
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0,
   2, 1, 2, 2, 2, 0, 0, 0, 3, 1, 0, 0, 3, 1, 6, 0,
   2, 4, 1, 2, 5, 2, 1, 9, 2, 2, 0, 0, 3, 1, 1, 0,
   2, 4, 4, 1, 5, 2, 2, 1, 5, 3, 2, 1, 2, 2, 2, 0,
   3, 3, 6, 6, 4, 1, 3, 3, 7, 4, 3, 10, 7, 4, 3, 3,
   5, 2, 5, 5, 3, 0, 0, 0, 6, 1, 0, 0, 6, 1, 1, 0,
   8, 7, 4, 4, 8, 2, 1, 2, 5, 2, 0, 0, 0, 3, 1, 0,
   8, 7, 7, 4, 8, 2, 4, 1, 5, 5, 2, 1, 5, 2, 2, 0,
   3, 9, 3, 6, 10, 9, 6, 6, 4, 7, 1, 3, 7, 4, 4, 3,
   11, 10, 8, 11, 11, 3, 3, 6, 9, 4, 1, 3, 7, 7, 4, 3,
   5, 10, 2, 5, 11, 5, 2, 5, 3, 3, 0, 0, 6, 6, 1, 0,
   8, 8, 7, 4, 1, 8, 7, 4, 8, 8, 2, 1, 5, 5, 2, 0,
   3, 9, 9, 3, 10, 9, 8, 6, 10, 9, 9, 6, 4, 7, 7, 1,
   11, 10, 10, 8, 11, 3, 9, 3, 2, 10, 9, 6, 9, 4, 7, 1,
   11, 5, 10, 8, 11, 11, 10, 8, 11, 11, 3, 3, 9, 9, 4, 1,
   5, 10, 10, 2, 11, 5, 10, 2, 11, 11, 5, 2, 3, 3, 3, 0]

def color (x : Frame (Fin 4)) : Fin 12 :=
  palette[(64*x.a.val + 16*x.b.val + 4*x.c.val + x.d.val)]?.getD 0

def tag (x : Frame Word) := color (lift (rank x) x)

def ops := [keep,ab,ac,ad,bc,bd,cd]

theorem mem_ops (s : Op) : s ∈ ops := by cases s <;> simp [ops]

def checkBall (x : Frame (Fin 4)) :=
  ops.all fun s => ops.all fun t =>
    decide (color (act x s) ≠ color (act x t) ∨ act x s = act x t)

def four := [(0 : Fin 4),1,2,3]
theorem mem_four (i : Fin 4) : i ∈ four := by
  simp [four]; omega

def row (a : Fin 4) := four.all fun b => four.all fun c =>
    four.all fun d => checkBall ⟨a,b,c,d⟩

set_option maxHeartbeats 1500000
theorem row0 : row 0 = true := by decide +kernel
theorem row1 : row 1 = true := by decide +kernel
theorem row2 : row 2 = true := by decide +kernel
theorem row3 : row 3 = true := by decide +kernel

theorem table : four.all row = true := by
  simp [four, row0, row1, row2, row3]

theorem small : Recovers color := by
  apply (recovery_iff _).mpr
  rintro ⟨a,b,c,d⟩ s t e
  have h := table
  simp only [List.all_eq_true, row, checkBall, decide_eq_true_eq] at h
  exact (h _ (mem_four a) _ (mem_four b) _ (mem_four c) _ (mem_four d)
    _ (mem_ops s) _ (mem_ops t)).resolve_left (fun hn => hn e)

theorem rank_act (x : Frame Word) (s : Op) : rank (act x s) = rank x := by
  funext u
  apply Fin.ext
  simp only [rank, below, ((perm x s).filter _).length_eq]

theorem upper : Recovers tag := by
  apply (recovery_iff _).mpr
  intro z s t he
  simp only [tag, rank_act, lift_act] at he
  apply reflect _ _ (rank z) _ (perm z s) (perm z t) (rank_inj z)
  rw [lift_act, lift_act]
  exact (recovery_iff _).mp small _ _ _ he

#print axioms upper
end Swap
