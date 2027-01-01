import FastLDMI.Dale.Method

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}

variable {x : Input C f q p r Q k}
    {y₀ : Step C.hub C.form s f A t}
    {z : Trek C.hub C.form s f (A::P) b}

variable [DecidableEq K]


namespace Input
include x y₀ z

theorem local_call (w₀ : Axis U) (d : Axis V) :
    Provided C A (method w₀ d C q p r k A (flag C.star p A).val)
      (rate k) (d.len+1) (width C p r A) (work d C p A) := by
  have price := x.priced (y₀:=y₀) (z:=z)
  have zero := x.admission (y₀:=y₀) (z:=z)
  apply extra (c:=rate k - 2) _ (by have := rate_le (k:=k);omega) width_pos
  rw [width,work]
  split
  · next u =>
    have d₀ : Dune.Input C.hub q C.form A p C.star C.dummy C.mate C.arms r k :=
      ⟨x.fullStar u,y₀.left,y₀.here,((flag_ok _ _ _).1.mp u).2,
       x.sparse.sub (subset_univ _),zero.zero,x.size⟩
    exact (Lagoon.provided (g₀:=x.place) (a₀:=price) (b₀:=x.prices)
      w₀ d C.blank C.pivot (Many.Extended.serves d k) d₀).mono
      (by unfold rate;omega) le_rfl le_rfl le_rfl
  next u =>
    have a := (x.bridge (y₀:=y₀) (z:=z)).no (Bool.eq_false_iff.mpr u)
    have j : A.zone ⊆ C.starᶜ := fun _ m => mem_compl.mpr (disjoint_left.mp a m)
    have v := x.mirror.sub j
    have d₀ : Brook.Input C.hub q C.form A C.star C.dummy C.mate :=
      ⟨⟨v.clean y₀.left,(v.bright Subset.rfl).mp y₀.here,
        (x.sparse.sub (subset_univ _)).side v,zero.zero,zero.single⟩,v,a⟩
    have b := (card_le_card j).trans (x.side.trans_le x.size)
    exact (Brook.provided (e₀:=x.place.toFrame) (y₀:=x.place.level) (b₀:=x.prices)
      (a₀:=price) d C.slots C.blank C.pivot C.arms (TJ.Extended.serves d k) d₀ b).mono
      (by unfold rate;omega) le_rfl le_rfl le_rfl
end Input


end
end FastLDMI.Dale
