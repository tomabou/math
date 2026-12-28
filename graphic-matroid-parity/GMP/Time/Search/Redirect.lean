import GMP.Time.Search.PriorityMerge

/-!
# Redirected parents retain their old order

At the pivot every batch predecessor equal to the anchor moves to the
new tip. Its position is just after the anchor. Among all predecessors
consulted by this merge the order, including equality, is unchanged.
-/

namespace GMP.Search.Climb

open UMP.HI UMP.HI.Config GMP.Graphic

variable {V F : Type} [DecidableEq V] {s : State V F} {x y g z u v : V} {p : List V}
  {f : Fork V} {c : Config V} {d : Step2 V} {k : ℕ}

def retarget (d : Step2 V) (x : V) := if x = d.c then d.tip else x

variable [Field F]

theorem shifted (sp : c.Splice s d) (l : s.labeled x = true) :
    c.height (s.pivot d) (retarget d x) = c.height s x ∧
    (s.pivot d).pos (retarget d x) =
      (if x = d.c then s.pos x + 1 else if s.pos d.c < s.pos x then s.pos x + 1 else s.pos x)
    ∧ (s.pivot d).pos (retarget d x) ≤ (s.pivot d).bound := by
  obtain ⟨a,b⟩ := sp.fresh _ l
  have hx := sp.budget x l
  by_cases eq : x = d.c
  · subst x
    refine ⟨by simpa [retarget] using sp.level_tip,?_,?_⟩
    · simp [State.pivot,retarget,State.shift]
    simp [State.pivot,retarget,State.shift]
    omega
  refine ⟨by simpa [retarget,eq] using sp.stable x l,?_,?_⟩
  · simp [State.pivot,retarget,eq,State.shift,b]
  simp only [State.pivot,retarget,eq,ite_false,State.shift,b]
  split <;> omega

theorem redirect_order (sp : c.Splice s d) (lx : s.labeled x = true)
    (ly : s.labeled y = true)
    (unique : ∀ u v, s.labeled u = true → s.labeled v = true → c.rank s u = c.rank s v → u = v) :
    c.rank (s.pivot d) (retarget d x) ≤ c.rank (s.pivot d) (retarget d y) ↔
      c.rank s x ≤ c.rank s y := by
  obtain ⟨hx,px,bx⟩ := shifted sp lx
  obtain ⟨hy,py,by'⟩ := shifted sp ly
  have same : c.height s x = c.height s y → s.pos x = s.pos y → x = y := by
    intro h p
    apply unique x y lx ly
    unfold Config.height at h
    simp [Config.rank,h,p]
  rw [rank_le bx by',rank_le (sp.budget x lx).le (sp.budget y ly).le,hx,hy,px,py]
  by_cases eq : x = y
  · subst y; simp
  have sep := mt (fun h : c.height s x = c.height s y ∧ s.pos x = s.pos y =>
    same h.1 h.2) eq
  split_ifs <;> subst_vars <;> omega

variable [Fintype V] [DecidableEq F]

theorem redirected (m : c.NewArm s f g) (space : c.Space s)
    (r : c.Route s x y f) (a : arrivals s f z) :
    (s.pivot (c.step s f g)).parent z = retarget (c.step s f g) (s.parent z) := by
  have old : (c.step s f g).old z := space.old (.inr (r.known z (f.contains s a.1)))
  have inside := m.inside (f.contains s a.1)
  simp [State.pivot,State.redirect,old.1,old.2,inside,retarget]

theorem insertion_keys (m : c.NewArm s f g) (space : c.Space s) (core : c.Core s)
    (r : c.Route s x y f) (a : arrivals s f z) (b : arrivals s f v) :
    key c (s.pivot (c.step s f g)) z ≤ key c (s.pivot (c.step s f g)) v ↔
      key c s z ≤ key c s v := by
  rw [key,key,redirected m space r a,redirected m space r b]
  exact redirect_order m.splice (core.ord.pred _ (r.known z (f.contains s a.1)))
    (core.ord.pred _ (r.known v (f.contains s b.1))) core.ord.unique

end GMP.Search.Climb
