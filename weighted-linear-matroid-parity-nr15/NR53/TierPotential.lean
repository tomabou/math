import NR53.TierCall
import NR53.Ready

/-! W.7. Four capped quantities suffice even when the tier changes between consecutive stages. They pay for small live sets and for every successful middle or lower augmentation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}

def stages (u w : ℕ) :=
  min w (3*u^6)*u^14 + min w (3*u^5)*u^15

def gains (u t : ℕ) :=
  min t (u^8)*u^12 + min t (u^5)*u^15

def reserve (u t w : ℕ) := stages u w + gains u t

theorem stage_mono {i j : ℕ} (u : ℕ) (h : i ≤ j) : stages u i ≤ stages u j := by
  unfold stages
  gcongr

theorem gain_mono {i j : ℕ} (u : ℕ) (h : i ≤ j) : gains u i ≤ gains u j := by
  unfold gains
  gcongr

theorem ready_small {e : ℕ} {A : Mat F r p} {c : Fin p → ℤ} {X : Snapshot r p e}
    (h : X.Ready A c) (z : Completed A K ∅) (l : 0 < X.live.card) :
    X.todo ≤ 3*X.live.card := by
  obtain ⟨_,_,_,q⟩ := h.recover z l
  have y := q.vertices.2
  have := h.exactCount
  unfold Snapshot.todo
  omega

end NR53.Interval
