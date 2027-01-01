import FastLDMI.Blocking.Pipe.Tree.SpreadRecord

/-! Every assignment in one contiguous slot interval, with frame preservation. -/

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

theorem fillSlot_value (e : Record N K) (i : ℕ) (s : Sheet N) (u : Fin N) :
    (e.fillSlot i s).value u = if u.val = i then e.slot u else s u := by
  unfold fillSlot
  by_cases h : u.val = i
  · subst i
    simp [u.isLt,slotValue]
  split
  · next g =>
      have n : u ≠ (⟨i,g⟩ : Fin N) := fun y => h (congrArg Fin.val y)
      simp [n,h]
  rfl

theorem fillSpan_value (e : Record N K) (s : Sheet N) (a : ℕ) (u : Fin N) :
    (e.fillSpan s a).value u =
      if e.beginAt ≤ u.val ∧ u.val < e.beginAt+a then e.slot u else s u := by
  induction a with
  | zero =>
    simp only [fillSpan,if_neg (by omega : ¬(e.beginAt ≤ u.val ∧ u.val < e.beginAt+0))]
  | succ n ih =>
    rw [fillSpan]
    simp only [fillSlot_value,ih]
    split_ifs <;> first | rfl | omega

theorem fill_here (h : e.covers u) (s : Sheet N) :
    (e.fillSpan s e.width).value u = e.slot u := by
  unfold covers stopAt at h
  rw [fillSpan_value,if_pos h]

theorem fill_other (h : ¬e.covers u) (s : Sheet N) :
    (e.fillSpan s e.width).value u = s u := by
  unfold covers stopAt at h
  rw [fillSpan_value,if_neg h]

end Record

end
end FastLDMI.Blocking.Tree
