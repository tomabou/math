import FastLDMI.Arms.TJ.Queue.Source

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

structure Program (h : V → V) (B : Matrix V V K) (s : Finset V)
    (l : List V) (C : V → V → K) (v : I → V → K)
    (z : I → Finset V) (L : List (Band I V K))
    (J : V → Board I K) (T : List (I × I)) (π : A → V) (H : I → I → K) : Prop where
  source : Source l π
  scheme : Scheme h B s l C v z L J T
  fit : Fits l J H
  nonempty : Nonempty A

namespace Program

theorem strict (p : Program h B s l C v z L J T π H) :
    ∀ i j, i ≤ j → H i j = 0 := by
  obtain ⟨a⟩ := p.nonempty
  have u := p.source.listed a
  rw [← p.fit _ u]
  exact (p.scheme.faces _ u).upper 0

theorem upper (p : Program h B s l C v z L J T π H) (ρ : I → K) :
    Dag.Ordered (view (symbols (feed π J H)) (wide A ρ)) := Lane.ordered p.strict

theorem score (p : Program h B s l C v z L J T π H)
    (o : Opt (env π J H v r) univ
      (env π J H v r (pos X.cap)) (env π J H v r (pos i)) S) :
    ∃ a, S = bundle a (pull S) ∧ Score l J v r X i (π a) (pull S) := by
  obtain ⟨a,w,x,y,g⟩ := source_rank (p.source.fit p.fit) (p.upper (TF.row v r)) o
  refine ⟨a,w,p.source.listed _,x,?_,?_⟩
  · intro j b
    obtain ⟨u,rfl⟩ := p.source.cover _ b
    exact y u
  intro j b k e
  obtain ⟨u,rfl⟩ := p.source.cover _ b
  exact p.source.earlier _ _ k (g u e)

theorem quiet (p : Program h B s l C v z L J T π H) (d : Axis V)
    (e : ∀ u ∈ Lane.tags A T, Refuted (symbols (feed π J H)) (wide A (TF.row v r)) univ u) :
    blank s r :=
  p.scheme.miss d (fun _ m _ n => p.source.refute p.fit
    (e _ (Lane.tag (p.scheme.order.has m n))))

end Program

end Queue

end
end FastLDMI.Arms.TJ
