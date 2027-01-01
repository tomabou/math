import FastLDMI.Blocking.Pipe.Tree.Gather

/-! The complete cost of the period's lens, availability mask and ticket list. -/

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

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

def openSheet (f : Forecast N K) (S : Finset (Fin N)) :=
  let v := gather f
  let u := populate S v.value
  let y := publish f.records
  Result.mk (u.value,y.value)
    (callWith 1+v.cost+callWith 2+u.cost+fields 2+callWith 1+y.cost+produce 2)

theorem openSheet_value (f : Forecast N K) (S : Finset (Fin N)) :
    (openSheet f S).value = ((populate S f.columns).value,f.claims) := by
  simp only [openSheet,(gather_spec f).1,(publish_spec f.records).1,Forecast.claims]

theorem openSheet_time (a : Agenda g A B k p q S ll b z₀ f) :
    (openSheet f S).cost ≤ 500*N+120 := by
  have h := a.extent
  have d := (record_count f.columns).trans h
  have x := a.record_count
  have y := (publish_spec f.records).2
  have t := (gather_spec f).2
  have v := populate_cost S f.columns
  simp only [openSheet,(gather_spec f).1]
  scalar_charges

structure Materialized (s : Sheet N) (S : Finset (Fin N)) (items : List (Record N K)) : Prop where
  filled : ∀ e ∈ items, ∀ i, e.covers i → s i = e.slot i
  untouched : ∀ i, (∀ e ∈ items, ¬e.covers i) → s i = rest S i

theorem materialized (a : Agenda g A B k p q S ll b z₀ f) :
    Materialized (populate S f.columns).value S f.columns :=
  ⟨fun _ h _ m => populate_at a.manifest.separate h m S,fun _ n => populate_none n S⟩

end
end FastLDMI.Blocking.Tree
