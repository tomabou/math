import GeneralMatching.Search.Cursor

/-! 同時に一段ずつ進む。先に始点に着いた側は待つ。 -/
namespace GM.Search
open Finset
noncomputable section
open WM WM.Machine

def finish (z : Result) : Result := ((z.1.1,z.1.2.reverse),z.2.1,z.2.2.reverse)
def len (z : Result) := z.1.2.length + z.2.2.length
def traveled (w : Duo) := w.1.2.1.length + w.2.2.1.length

abbrev Hints := Option Slab × Option Slab

def final (c t : Cursor) : Result := ((c.1,c.2.1),t.1,t.2.1)

def proceed (n : ℕ) (c t : Cursor) (a b : Option Slab) : Duo ⊕ Result :=
  if a.isSome || b.isSome then .inl (march n c a,march n t b) else .inr (final c t)

def contact (n : ℕ) (c t : Cursor) (a b : Option Slab) : Duo ⊕ Result :=
  if decide (c.1 = t.1) then .inr (final c t)
  else
    (Trie.get n t.2.2 c.1).elim
      ((Trie.get n c.2.2 t.1).elim (proceed n c t a b)
        (fun v => .inr ((t.1,v),t.1,t.2.1)))
      (fun v => .inr ((c.1,c.2.1),c.1,v))

def meetStep (n : ℕ) (r : ℕ → Option Slab) (w : Duo) :=
  contact n w.1 w.2 (r w.1.1) (r w.2.1)

def One (B : Board) (s : Paint) (n i j : ℕ) (w : Duo) (u : Duo ⊕ Result) :=
  u.elim (fun v => Walking B s n i j v.1 v.2 ∧ traveled w < traveled v)
    (fun z => Hit B s i j (finish z) ∧ traveled w ≤ 2*len z)

variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

variable {c u' : Cursor} {a' b' : Option Slab} {p : Road}

theorem Walking.touch (h : Walking B s n i j c u') (l : Forest B s) (sm : Peel.Short n B.R)
    (eq : Trie.get n u'.2.2 c.1 = some p) :
    Pivot B s i j c.1 c.1 c.2.1.reverse p.reverse ∧ u'.2.1.length ≤ c.2.1.length := by
  have log := h.right.log _ (h.left.here sm)
  rw [eq] at log
  obtain ⟨t,v,hx⟩ := log
  have ne : s c.1 ≠ start := fun r => (mem_sdiff.mp (h.right.trail.cover hx)).2
    (mem_free.mpr ⟨(mem_light.mp h.left.index).1,r⟩)
  exact ⟨⟨h.left.trail,t,h.apart.mono_right v,t.excludes l,h.left.trail.excludes l,.inl rfl⟩,h.left_le ne⟩

theorem Walking.step (h : Walking B s n i j c u') (l : Forest B s) (sm : Peel.Short n B.R)
    (r : StepsAt B s c.1 a') (w : StepsAt B s u'.1 b') :
    One B s n i j (c,u') (contact n c u' a' b') := by
  unfold contact
  simp only [decide_eq_true_eq]
  split
  · rename_i eq
    have na := h.left.trail.excludes l
    have nb := h.right.trail.excludes l
    exact ⟨⟨h.left.trail,h.right.trail,h.apart,eq.symm ▸ nb,eq ▸ na,.inl eq⟩,
      by simp only [traveled,len,final]; omega⟩
  rename_i ne
  cases eq : Trie.get n u'.2.2 c.1 with
  | some p =>
    obtain ⟨t,v⟩ := h.touch l sm eq
    exact ⟨t,by simp only [traveled,len]; omega⟩
  | none =>
    have x := h.right.log _ (h.left.here sm)
    rw [eq] at x
    cases eq' : Trie.get n c.2.2 u'.1 with
    | some p =>
      obtain ⟨t,v⟩ := h.swap.touch l sm eq'
      exact ⟨t.swap,by simp only [traveled,len]; omega⟩
    | none =>
      have y := h.left.log _ (h.right.here sm)
      rw [eq'] at y
      simp only [Option.elim,proceed,Bool.or_eq_true]
      split
      · rename_i hr
        refine ⟨h.next sm ne x y r w,?_⟩
        simp only [traveled,march_length]
        split_ifs <;> first | omega | tauto
      · rename_i hn
        have h1 : a' = none := by cases a' <;> simp_all only [Option.isSome_some, true_or,not_true_eq_false]
        have h2 : b' = none := by cases b' <;> simp_all only [Option.isSome_some, or_true,not_true_eq_false]
        subst a' b'
        exact ⟨⟨h.left.trail,h.right.trail,h.apart,x,y,.inr ⟨r,w⟩⟩,
          by simp only [traveled,len,final]; omega⟩

def leftOver (B : Board) (w : Duo) := 2*B.R.card - traveled w

theorem Walking.below (h : Walking B s n i j c u') (l : Forest B s) :
    traveled (c,u') < 2*B.R.card := by
  have := h.left.length l
  have := h.right.length l
  unfold traveled; dsimp only; omega

end
end GM.Search

