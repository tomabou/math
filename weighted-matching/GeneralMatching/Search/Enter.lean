import GeneralMatching.Search.Numbers

/-! 未到達の対を交互森に追加する。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}


theorem Hop.change (h : Hop B s i j f e k) (a : t i = s i) (b : t j = s j)
    (c : t k = s k) : Hop B t i j f e k :=
  ⟨h.enter,h.leave,b.trans h.label,a.trans h.child,by rw [Outer,c]; exact h.parent⟩

theorem Legal.grow (h : Legal B s d) (r : Arc B a e i) (m : Arc B i f j)
    (p : Outer s a) (l : s i = waitFor f) (q : s j = waitFor f)
    (one : t i = fork e f) (two : t j = out i)
    (keep : ∀ x, x ≠ i → x ≠ j → t x = s x) : Legal B t d := by
  have fi : Far s i := far_iff.mpr ⟨f,l⟩
  have fj : Far s j := far_iff.mpr ⟨f,q⟩
  have o {x} (w : Outer s x) := keep x (w.ne_far fi) (w.ne_far fj)
  have new : Hop B t j i f e a :=
    ⟨m.symm,r.symm,one,two,by rw [Outer,o p]; exact p⟩
  have old {u v y w z} (a : Hop B s u v y w z) : Hop B t u v y w z :=
    a.change (o a.outer) (keep v (a.inner.ne_far fi) (a.inner.ne_far fj)) (o a.parent)
  have same : ∀ x, t x = start ↔ s x = start := by
    intro x
    by_cases hi : x = i
    · subst x; simp [one,l,fork,waitFor,start]
    by_cases hj : x = j
    · subst x; simp [two,q,out,waitFor,start]
    rw [keep _ hi hj]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx y hy
    have hi : x ≠ i := fun h' => by subst x; simp [one,fork,waitFor] at hy
    have hj : x ≠ j := fun h' => by subst x; simp [two,out,waitFor] at hy
    rw [keep _ hi hj] at hy
    obtain ⟨z,b,c⟩ := h.wait _ hx _ hy
    refine ⟨z,b,(keep z ?_ ?_).trans c⟩
    · rintro rfl
      have eq : f = y := by simpa [waitFor] using l.symm.trans c
      subst y; exact hj (b.symm.unique m)
    · rintro rfl
      have eq : f = y := by simpa [waitFor] using q.symm.trans c
      subst y; exact hi (b.symm.unique m.symm)
  · intro x hx y z he
    by_cases hi : x = i
    · subst x
      obtain ⟨rfl,rfl⟩ : e = y ∧ f = z := by simpa [fork] using one.symm.trans he
      exact ⟨_,_,new⟩
    have hj : x ≠ j := fun h' => by subst x; simp [two,out,fork] at he
    rw [keep _ hi hj] at he
    obtain ⟨_,_,a⟩ := h.pair _ hx _ _ he
    exact ⟨_,_,old a⟩
  · intro x hx y he
    by_cases hj : x = j
    · subst x
      obtain rfl : i = y := by simpa [out] using two.symm.trans he
      exact ⟨_,_,_,new⟩
    have hi : x ≠ i := fun h' => by subst x; simp [one,fork,out] at he
    rw [keep _ hi hj] at he
    obtain ⟨_,_,_,a⟩ := h.up _ hx _ he
    exact ⟨_,_,_,old a⟩
  · intro P base step x hx ox
    have prev := h.ground P (fun y hy e => base y hy ((same y).mpr e))
      (fun _ _ _ _ _ a => step _ _ _ _ _ (old a))
    by_cases hi : x = i
    · subst x; exact (not_outer new.inner ox).elim
    by_cases hj : x = j
    · subst x; exact step _ _ _ _ _ new (prev a r.left p)
    apply prev x hx; rw [Outer,keep _ hi hj] at ox; exact ox
  · have eq : free B t = free B s := by ext; simp only [mem_free,same]
    exact (congrArg Finset.card eq).trans h.count

theorem Legal.edges (h : Legal B s d) (r : B'.R = B.R) (g : B'.g = B.g)
    (same : ∀ i ∈ B.R, ∀ e, (s i).1 = some e → e ∈ B'.E)
    (right : ∀ i ∈ B.R, ∀ e f, s i = fork e f → f ∈ B'.E) : Legal B' s d := by
  have lift {u v e} (a : Arc B u e v) (m : e ∈ B'.E) : Arc B' u e v :=
    ⟨r.symm ▸ a.left,r.symm ▸ a.right,a.ne,m,g.symm ▸ a.edge⟩
  have keep {i j f e k} (a : Hop B s i j f e k) : Hop B' s i j f e k :=
    ⟨lift a.enter (right _ a.leave.left _ _ a.label),
      lift a.leave (same _ a.leave.left _ (by rw [a.label]; rfl)),a.label,a.child,a.parent⟩
  refine ⟨⟨?_,?_,?_,?_⟩,by rw [free,r]; exact h.count⟩
  · intro i hi e he
    rw [r] at hi
    obtain ⟨j,a,b⟩ := h.wait _ hi _ he
    exact ⟨j,lift a (same _ hi _ (by rw [he]; rfl)),b⟩
  · intro j hj e f hk
    rw [r] at hj
    obtain ⟨_,_,a⟩ := h.pair _ hj _ _ hk
    exact ⟨_,_,keep a⟩
  · intro i hi j hk
    rw [r] at hi
    obtain ⟨_,_,_,a⟩ := h.up _ hi _ hk
    exact ⟨_,_,_,keep a⟩
  · intro P base step
    rw [r] at base ⊢
    exact h.ground _ base (fun _ _ _ _ _ a => step _ _ _ _ _ (keep a))

end
end GM.Search

