import FastLDMI.Blocking.Pipe.Tree.ForecastSpec

/-! One disjoint interval per site and per pair of query columns. -/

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

namespace Record

def beginAt : Record N K → ℕ
  | .retire X _ => X.base
  | .ask r => r.date

def width : Record N K → ℕ
  | .retire X _ => X.size
  | .ask _ => 2

def stopAt (e : Record N K) := e.beginAt + e.width

def covers (e : Record N K) (i : Fin N) := e.beginAt ≤ i.val ∧ i.val < e.stopAt

def Apart (e r : Record N K) := e.stopAt ≤ r.beginAt ∨ r.stopAt ≤ e.beginAt

theorem positive (e : Record N K) : e.beginAt < e.stopAt := by
  cases e with
  | retire X _ => exact X.positive
  | ask => exact Nat.lt_add_of_pos_right (by decide : 0 < 2)

theorem separate {e r : Record N K} (a : e.Apart r) (h : e.covers u) (g : r.covers u) :
    False := by
  unfold Apart at a
  unfold covers at h g
  omega

theorem overlap {e r : Record N K}
    (q : items.Pairwise Apart) (a : e ∈ items) (v : r ∈ items)
    (h : e.covers u) (g : r.covers u) : e = r := by
  induction items with
  | nil => cases a
  | cons x xs ih =>
    obtain ⟨b,c⟩ := List.pairwise_cons.mp q
    rcases List.mem_cons.mp a with rfl|p <;> rcases List.mem_cons.mp v with t|t
    · exact t.symm
    · exact (separate (b _ t) h g).elim
    · subst r;exact (separate (b _ p) g h).elim
    exact ih c p t

end Record

end
end FastLDMI.Blocking.Tree
