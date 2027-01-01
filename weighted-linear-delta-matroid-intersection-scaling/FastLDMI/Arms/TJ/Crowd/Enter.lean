import FastLDMI.Arms.TJ.Crowd.Awake

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Crowd

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


def Reached (h : V → V) (B : Matrix V V K) (t : Finset V) (g : V → K)
    (l : List V) (C : V → V → K) (P : List (Site V K)) :=
  (∃ j ∈ l, hit h B t g (C j)) ∨ ∃ H ∈ P, hit h B t g (B H.pivot)

def Fork (h : V → V) (B : Matrix V V K) (v : Finset V) (l : List V)
    (C : V → V → K) (P : List (Site V K)) (X : Site V K) :=
  X.zone.card ≤ 2 ∨
  ∃ D M s t u f g, P = D ++ M ∧
    March h B v D ((s ∪ t) ∪ u) ∧
    Clean h B s ∧ Clean h B t ∧ Cross B s t f g ∧
    (∀ Y ∈ M ++ [X], Y.zone ⊆ s ∧ ∀ r, ¬Y.off r → hit h B s f r) ∧
    Reached h B t g l C D

theorem incoming_hit (z : Span h B s l C) (q : March h B s P u)
    (a : Clean h B s) (r : Clean h B t)
    (m : Reached h B t g l C P) (f : V → K) :
    ∃ j ∈ l, ∃ t', Packet h t t' ∧ ((start (C j) f).process h B P).F (echo B t' g) ≠ 0 := by
  have e (t') (x : Packet h t t')
      (y : ¬ (∀ j ∈ l, ((start (C j) f).process h B P).F (echo B t' g) = 0)) :
      ∃ j ∈ l, ∃ t', Packet h t t' ∧
      ((start (C j) f).process h B P).F (echo B t' g) ≠ 0 := by
    push Not at y
    obtain ⟨j,b,n⟩ := y
    exact ⟨j,b,t',x,n⟩
  rcases m with ⟨j,w,n⟩|⟨H,w,n⟩
  · obtain ⟨t',u,p⟩ := n.response r
    exact e t' u (fun y => p ((incoming z q a y).1 j w))
  obtain ⟨t',u,p⟩ := n.response r
  exact e t' u (fun y => p ((incoming z q a y).2 H w))

theorem reaches (d : Axis V) (z : Span h B v l C) (k : Clean h B v)
    (q : March h B v P ((s ∪ t) ∪ u))
    (c : Cross B s t f g) (n : Cross B (s ∪ t) u 0 0)
    (r : Clean h B t) (b : ∃ j ∈ t, g j ≠ 0) : Reached h B t g l C P := by
  classical
  obtain ⟨_,_,_,_,_,_,w⟩ := ScanView.compute_part d r g
  obtain ⟨L,v,o⟩ := w.pour
  obtain ⟨i,u⟩ := w.touched b
  have p := (o.cover _).mpr ⟨i,u,rfl⟩
  cases L with
  | nil => simp at p
  | cons H L =>
    have j := w.in_cut o (c.swap k.alt)
    rw [union_comm t s] at j
    obtain ⟨y,x,e,m,_⟩ := (j.zero n).step
    obtain ⟨j,h,hj⟩ := (o.cover H).mp (.head _)
    rw [e] at q
    rcases awake z q m x k with ⟨j,b,d⟩|⟨Y,u,d⟩
    · exact .inl ⟨j,b,(w.exact _).mpr ⟨_,h,hj.symm ▸ d⟩⟩
    exact .inr ⟨_,u,(w.exact _).mpr ⟨_,h,hj.symm ▸ d⟩⟩

end Crowd

end
end FastLDMI.Arms.TJ
