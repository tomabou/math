import FastLDMI.Blocking.Pipe.Tree.Elevation

/-! Temporal invariant. Lost rows are closed on every current site and on every future group. -/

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

def Quiet (s : Sheet N) (ll : List (Group N K)) (b : ℕ) (j : Fin N) :=
  (s j).row.stop ≤ b ∧ ∀ Y ∈ ll, Y.stamp ≤ (s j).row.start ∨ (s j).row.stop < Y.stamp

structure View (s : Sheet N) (S : Finset (Fin N)) (ll : List (Group N K))
    (b : ℕ) (items : List (Record N K)) : Prop where
  source : ∀ i ∈ S, s i = Entry.mk ⟨i,0,N⟩ ⟨i,0⟩ true
  ordered : ∀ i j, i ≤ j → ¬opens (s j).row (s i).col
  filled : ∀ e ∈ items, ∀ i, e.covers i → s i = e.slot i
  absent : ∀ i ∉ S, (∀ e ∈ items, ¬e.covers i) → Quiet s ll b i

theorem Materialized.view (c : Materialized s S items)
    (m : Manifest p ll b n items) (h : Below p S) : View s S ll b items := by
  refine ⟨?_,fun _ _ w => c.no_open m h w,c.filled,?_⟩
  · intro i j
    rw [c.low m (h _ j),rest,if_pos j]
  intro i j v
  unfold Quiet
  rw [c.untouched i v,rest,if_neg j]
  exact ⟨Nat.zero_le _,fun _ _ => .inr (Nat.succ_pos _)⟩

theorem View.upper (c : View s S ll b items) (z : Physical N K) : Tri (sheetRaw s z) := by
  intro i j m
  rw [sheet_apply,if_neg (c.ordered _ _ m)]

theorem View.contains (c : View s S ll b items) : S ⊆ available s := by
  intro i m
  rw [mem_available,c.source i m]

end
end FastLDMI.Blocking.Tree
