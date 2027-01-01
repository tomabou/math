import FastLDMI.Blocking.Pipe.Tree.Sheet

/-! Contiguous writes for one slot interval. The local index uses subtraction and reversal. -/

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

namespace Record

def slotValue (e : Record N K) (i : Fin N) :=
  Result.mk (e.slot i)
    (readNode 2+fields 3+fields 3+fields 2+5*test1+9*arith1+
      produce 3+produce 2+produce 3)

def fillSlot (e : Record N K) (i : ℕ) (s : Sheet N) :=
  if h : i < N then
    let a := e.slotValue ⟨i,h⟩
    Result.mk (Function.update s ⟨i,h⟩ a.value)
      (test1+callWith 2+a.cost+fields 3+3*store1+produce 1)
  else Result.mk s (test1+produce 1)

def fillSpan (e : Record N K) (s : Sheet N) : ℕ → Result (Sheet N)
  | 0 => ⟨s,test1+produce 1⟩
  | t+1 =>
    let a := e.fillSpan s t
    let v := e.fillSlot (e.beginAt+t) a.value
    ⟨v.value,test1+arith1+callWith 3+a.cost+fields 3+arith1+callWith 3+v.cost+produce 1⟩

theorem fillSlot_time (e : Record N K) (i : ℕ) (s : Sheet N) :
    (e.fillSlot i s).cost ≤ 120 := by
  unfold fillSlot
  split <;> simp only [slotValue] <;> scalar_charges

theorem fillSpan_time (e : Record N K) (s : Sheet N) (a : ℕ) :
    (e.fillSpan s a).cost ≤ 180*a+10 := by
  induction a with
  | zero => simp only [fillSpan];scalar_charges
  | succ n ih =>
    simp only [fillSpan]
    have q := e.fillSlot_time (e.beginAt+n) (e.fillSpan s n).value
    scalar_charges

end Record

end
end FastLDMI.Blocking.Tree
