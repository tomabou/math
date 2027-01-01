import FastLDMI.Arms.DNS.Cut
import FastLDMI.Arms.Slice
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Install a compact survey under its physical pivot indices

This is a transport of proof witnesses. The site list and its ordering
are unchanged, and no operations on the survey take place.
-/

open Coordinates
variable [Fintype V] {P Q R : List (Site V K)} {f g : V → K}
    {I : Type} {A : I → Site V K} {D : Finset I}

omit [DecidableEq V] in
theorem tagged (v : Survey h B s f A D) :
    ∃ M : V → Site V K, ∀ i ∈ D, M (A i).pivot = A i := by
  classical
  let M (x : V) :=
    if y : ∃ i ∈ D, (A i).pivot = x then A y.choose
    else ⟨∅,x,0⟩
  refine ⟨M,?_⟩
  intro i a
  have y : ∃ j ∈ D, (A j).pivot = (A i).pivot := ⟨i,a,rfl⟩
  unfold M
  rw [dif_pos y]
  have e : y.choose = i := by
    by_contra k
    obtain ⟨m,p⟩ := y.choose_spec
    exact disjoint_left.mp (v.disjoint _ m _ a k) (v.active _ m).mem (p.symm ▸ (v.active i a).mem)
  exact congrArg A e

theorem physical (v : Visible h B s f P u) :
    ∃ (M : V → Site V K) (E : Finset V),
      Survey h B s f M E ∧ Poured h B s M E P u := by
  obtain ⟨I,A,D,w,q⟩ := v.chart
  obtain ⟨M,p⟩ := tagged w
  let E := D.image (fun i => (A i).pivot)
  have y (j : V) (e : j ∈ E) : ∃ i ∈ D, (A i).pivot = j ∧ M j = A i := by
    obtain ⟨i,m,h⟩ := mem_image.mp e
    exact ⟨i,m,h,by rw [← h];exact p i m⟩
  have z (x) : dark M E x ↔ dark A D x := by
    constructor
    · intro a i m
      have d := a _ (show (A i).pivot ∈ E from mem_image_of_mem _ m)
      rw [p _ m] at d
      exact d
    intro a j e
    obtain ⟨i,m,_,r⟩ := y _ e
    rw [r];exact a _ m
  have proj (H : Site V K → Prop) :
      (∃ i ∈ D, H (A i)) ↔ (∃ j ∈ E, H (M j)) := by
    constructor
    · rintro ⟨i,m,u⟩
      exact ⟨_,mem_image_of_mem _ m,by rw [p _ m];exact u⟩
    rintro ⟨j,e,u⟩
    obtain ⟨i,m,_,r⟩ := y _ e
    exact ⟨i,m,r ▸ u⟩
  refine ⟨M,E,⟨⟨w.clean,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,⟨q.march,?_,?_⟩⟩
  · intro j e
    obtain ⟨i,m,_,r⟩ := y _ e
    rw [r];exact w.sub _ m
  · intro j e
    obtain ⟨i,m,_,r⟩ := y _ e
    rw [r];exact w.active _ m
  · intro i a j b c
    obtain ⟨x,p,d,t⟩ := y _ a
    obtain ⟨v,q,e,r⟩ := y _ b
    rw [t,r]
    exact w.disjoint _ p _ q (fun u => c (d.symm.trans (u.symm ▸ e)))
  · intro i a j b c
    obtain ⟨x,p,d,t⟩ := y _ a
    obtain ⟨v,q,e,r⟩ := y _ b
    rw [t,r]
    exact w.orth _ p _ q (fun u => c (d.symm.trans (u.symm ▸ e)))
  · intro j e
    obtain ⟨i,m,_,r⟩ := y _ e
    rw [r];exact w.source _ m
  · exact fun x p e => w.off _ p ((z _).mp e)
  · intro x a e j b
    obtain ⟨i,m,_,r⟩ := y _ b
    rw [r];exact w.vanish _ a ((z _).mp e) _ m
  · exact fun r => (w.exact r).trans (proj (fun X => ¬X.off r))
  · exact fun X => (q.cover X).trans (proj (fun Y => Y = X))
  exact fun j a => (z j).mpr (q.rest j a)

theorem visible_join (a : s.Nonempty) (b : s.card ≤ t.card) (w : Cross B s t f g)
    (z : ∃ j ∈ t, g j ≠ 0) (v : Visible h B s f P u)
    (l : Slice h B u Q) (r : Slice h B t R) :
    Slice h B (s ∪ t) (P ++ Q ++ R) := by
  obtain ⟨M,E,y,q⟩ := physical v
  exact .join a b w z y q l r

end FastLDMI.Arms.DNS
