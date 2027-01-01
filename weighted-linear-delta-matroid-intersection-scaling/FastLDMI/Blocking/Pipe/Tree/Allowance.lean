import FastLDMI.Blocking.Pipe.Tree.Agenda

/-! Period allowance. Small top sites carry credit through the end of a slab. -/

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

def credit (quota : ℕ) (ll : List (Group N K)) : ℕ :=
  match ll.getLast? with
  | none => 0
  | some X => if X.size ≤ quota then quota else 0

@[simp] theorem credit_nil : credit quota ([] : List (Group N K)) = 0 := rfl

theorem credit_last (ll : List (Group N K)) (X : Group N K) (quota : ℕ) :
    credit quota (ll++[X]) = if X.size ≤ quota then quota else 0 := by
  simp [credit]

theorem credit_bound (ll : List (Group N K)) (quota : ℕ) :
    credit quota ll ≤ quota := by
  unfold credit
  split
  · omega
  split <;> omega

def costRate (k N : ℕ) := 3*(expense k+500)*(N+1)

structure Pace (quota acc : ℕ) (ll : List (Group N K)) (b : ℕ) (f : Forecast N K) : Prop where
  throttle : 0 < acc → f.finish.date+acc ≤ b + max acc (2*quota)
  limit : ∀ r ∈ f.claims, f.finish.date ≤ r.tag.date + 2 + 2*quota
  halt : credit quota f.finish.path = 0 ∨ b+quota ≤ f.finish.date+acc
  initial : acc = 0 → ll ≠ [] → 0 < f.finish.date - b ∧
    (credit quota ll = quota ∨ b+quota ≤ f.finish.date)

theorem Pace.slab (e : Pace quota 0 ll b f) (h : ll ≠ []) :
    quota + credit quota f.finish.path ≤ 2*(f.finish.date-b) + credit quota ll := by
  have v := e.halt
  have g := (e.initial rfl h).2
  have y := credit_bound f.finish.path quota
  omega

end
end FastLDMI.Blocking.Tree
