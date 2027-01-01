import FastLDMI.Blocking.Pipe.Tree.ColumnOrder

/-! End-to-end label count and list lengths. -/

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

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

theorem Placed.count (x : Placed p b ll) : p+mass ll ≤ b := by
  induction ll generalizing p with
  | nil => exact x.proper
  | cons X l ih =>
    have a := x.limits X (.head _)
    have e := List.pairwise_cons.mp x.ordered
    have y : Placed X.bound b l := ⟨a.2,fun Y v =>
      ⟨e.1 Y v,(x.limits _ (.tail _ v)).2⟩,e.2⟩
    have q := ih y
    rw [mass_cons]
    unfold Group.bound at q
    omega

theorem Agenda.extent (y : Agenda g A B k p q S ll b z₀ f) :
    (f.columns.map Record.width).sum ≤ N := by
  have a := y.cap
  have w := y.start.placed.count
  have u := y.finish.le
  have t := y.le
  omega

theorem record_count (items : List (Record N K)) :
    items.length ≤ (items.map Record.width).sum := by
  induction items with
  | nil => exact le_rfl
  | cons e es ih =>
    have v := e.positive
    unfold Record.stopAt at v
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem Agenda.record_count (y : Agenda g A B k p q S ll b z₀ f) :
    f.records.length ≤ N := by
  have h := (Tree.record_count _).trans y.extent
  rw [Forecast.columns,List.length_append] at h
  exact (Nat.le_add_right ..).trans h

theorem Agenda.claim_count (y : Agenda g A B k p q S ll b z₀ f) :
    f.claims.length ≤ N := (List.length_filterMap_le _ _).trans y.record_count

end
end FastLDMI.Blocking.Tree
