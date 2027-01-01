import FastLDMI.Blocking.Pipe.Tree.HabitatStep

/-! Taking the two elements from a leaf's previously materialized sparse list. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

structure Ends (g : Fin N → Fin N) (X : Group N K) (u v : Fin N) : Prop where
  size : X.size = 2
  zone : X.site.zone = {u,v}
  first : g v = g u
  distinct : v ≠ u

theorem pair_eq (w : Whole g {u,v}) (y : Binary g) : g v = g u := by
  obtain ⟨j,⟨e,n⟩,_⟩ := y.other u
  have d : ∀ j, g j = g u → j = u ∨ j = v := by
    intro j q
    simpa using w u (by simp) j q
  rcases d j e with h|h
  · have p := d _ (y.fix u)
    rcases p with x|x
    · subst j;contradiction
    exact x ▸ y.fix u
  exact h ▸ e

theorem Worn.ends (a : Worn g A B k p z₀ X) (l : X.size ≤ 2) (axis : Axis (Fin N)) :
    ∃ u v, Coordinates.order axis X.site.zone = [u,v] ∧ Ends g X u v := by
  have e := Nat.le_antisymm l a.minimum
  obtain ⟨u,v,h⟩ := List.length_eq_two.mp ((Coordinates.length_order axis _).trans
    (a.suits.size.symm.trans e))
  have q := Coordinates.order_set axis X.site.zone
  rw [h] at q
  have t : X.site.zone = {u,v} := by simpa using q.symm
  have n := Coordinates.order_nodup axis X.site.zone
  rw [h] at n
  exact ⟨u,v,h,e,t,pair_eq (t ▸ a.suits.flag.active.whole) a.suits.flag.clean.binary,
    (show u ≠ v from by simpa using n).symm⟩

end
end FastLDMI.Blocking.Tree
