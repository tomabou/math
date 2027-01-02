import NR15.Summit.Opening

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Summit

open NR53 NR15.Digit NR15.Root NR15.Control Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : Machine F S X} {d : Plan}
namespace Work
variable (w : Work a d)

theorem two (t : Stage F) : (2:ℝ) ≤ t.rows := by
  have h : 2*t.comparison.card+ (∅ : Selection t.rows).card = t.rows := t.full.2
  rw [card_empty] at h
  have y := t.bounds.2.1
  exact_mod_cast (show 2 ≤ t.rows by omega)

theorem idle_at (t : Stage F) (s : S) (h : w.go t s ≠ true) :
    w.next t s = s ∧ w.due t s = idle t := by
  rw [next,due,ite_eq_right h,ite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem due_one (p : Good a t s) : 1 ≤ w.due t s := by
  rw [due]
  split
  next y =>
    obtain ⟨z,u,r,_⟩ := w.advance t s p (of_decide_eq_true y)
    linarith only [r,w.fee_one z u.le]
  exact (each_row d t).1

theorem progress (p : Good a t s) (h : w.go t s = true)
    (pre : Past t (a.read t s) c l) :
    Good a t (w.next t s) ∧
    ∃ b z, Past t (a.read t (w.next t s)) (c.append b) (l++z) ∧
      0 < b.area+b.special ∧
      w.due t s + w.grant t (w.next t s) ≤ w.grant t s + d.price t b z := by
  obtain ⟨y,j,_,e⟩ := w.advance t s p (of_decide_eq_true h)
  obtain ⟨m,ds,v,u⟩ := w.settle y j.pos j.le
  obtain ⟨z,b,k,q,r⟩ := j.advance p.2.1 pre v
  obtain ⟨f,o⟩ := u b r
  rw [next,due,ite_eq_left h,ite_eq_left h]
  refine ⟨⟨w.end_ok y j.pos j.le,z,_,_,k⟩,b,m,k,q,?_⟩
  unfold grant
  linarith only [e,f,o,d.enough t j.pos,two t]

theorem remain (p : Good a t s) : Good a t (w.next t s) := by
  by_cases h : w.go t s = true
  · obtain ⟨_,_,u⟩ := p.2.2
    exact (w.progress p h u).1
  rw [(w.idle_at t s h).1];exact p

end Work
end NR15.Summit
