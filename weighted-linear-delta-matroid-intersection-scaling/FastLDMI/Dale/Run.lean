import FastLDMI.Dale.Total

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


def useAll (w₀ : Axis U) (d : Axis V) (C : Context U V K) (q : V → V) (p : V)
    (r : List V) (k : ℕ) :=
  Weir.compile d C.form (flag C.star p) (method w₀ d C q p r k)

namespace Input
include x

theorem room (d : Axis V) : Fintype.card U ≤ d.len := by
  rw [Axis.length_eq]
  exact Fintype.card_le_of_injective _ x.place.inj

theorem limits (d : Axis V) (a : Trek C.hub C.form s f P b) :
    charge (width C p r) P ≤ 301*(r.length+1) ∧
    count (work d C p) P ≤ 10*(d.len+1) := by
  obtain ⟨y,z⟩ := x.sum d a
  have m := (card_le_card (show s \ C.star ⊆ C.starᶜ from
    fun i n => mem_compl.mpr (mem_sdiff.mp n).2)).trans x.side.le
  have v := (card_le_univ s).trans d.length_eq.symm.le
  unfold bound at y
  unfold total at z
  split_ifs at y z <;> omega

theorem run (w₀ : Axis U) (d : Axis V) (a : Trek C.hub C.form s f P b) :
    Provided C (full s f p) (useAll w₀ d C q p r k P)
      (rate k) (d.len+1) (charge (width C p r) P) (count (work d C p) P) := by
  induction P generalizing s with
  | nil =>
    have y := a.march.last
    subst b
    exact Weir.base (ch:=rate_le) _ a.dark
  | cons A P ih =>
    obtain ⟨t,y,u⟩ := Ford.step a
    exact combine_ok (ch:=rate_le) (room:=x.room d) (x.bridge (z:=a) (y₀:=y))
      (x.sparse.sub (subset_univ _)).sparse ((flag_ok _ _ _).2.trans (by decide))
      width_pos work_pos (x.limits d u).2 (x.local_call (y₀:=y) (z:=a) w₀ d) (ih u)

end Input


end
end FastLDMI.Dale
