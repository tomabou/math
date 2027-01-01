import FastLDMI.Blocking.Pipe.Tree.IntervalPaint

/-! Filling a sheet from the uniquely owned intervals. -/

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

def populate (S : Finset (Fin N)) : List (Record N K) → Result (Sheet N)
  | [] =>
    let y := clearSheet S
    ⟨y.value,readNode 0+callWith 1+y.cost+produce 1⟩
  | e::es =>
    let r := populate S es
    let y := e.fillSpan r.value e.width
    ⟨y.value,readNode 2+callWith 2+r.cost+readNode 2+fields 3+arith1+callWith 3+y.cost+produce 1⟩

theorem populate_at (a : items.Pairwise Record.Apart) (h : e ∈ items)
    (m : e.covers u) (S : Finset (Fin N)) : (populate S items).value u = e.slot u := by
  induction items with
  | nil => cases h
  | cons x xs ih =>
    simp only [populate]
    obtain ⟨q,d⟩ := List.pairwise_cons.mp a
    rcases List.mem_cons.mp h with rfl|v
    · exact Record.fill_here m _
    rw [Record.fill_other (fun z => Record.separate (q _ v) z m)]
    exact ih d v

theorem populate_none (h : ∀ e ∈ items, ¬e.covers u) (S : Finset (Fin N)) :
    (populate S items).value u = rest S u := by
  induction items with
  | nil => exact congrFun (clearSheet_spec S).1 u
  | cons x xs ih =>
    simp only [populate]
    rw [Record.fill_other (h _ (.head _))]
    exact ih (fun _ e => h _ (.tail _ e))

theorem populate_cost (S : Finset (Fin N)) (items : List (Record N K)) :
    (populate S items).cost ≤ 180*(items.map Record.width).sum + 60*items.length+40*N+30 := by
  induction items with
  | nil =>
    have t := (clearSheet_spec S).2
    simp only [populate,List.map_nil,List.sum_nil,List.length_nil]
    scalar_charges
  | cons x xs ih =>
    have t := x.fillSpan_time (populate S xs).value x.width
    simp only [populate,List.map_cons,List.sum_cons,List.length_cons]
    scalar_charges

end
end FastLDMI.Blocking.Tree
