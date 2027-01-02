import NR15.Flag.Parcel

/-! Recovery of each slot's schedule and reverse address
map from the sparse writes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

variable {x : Root F}

theorem slots (h : j < i) :
    (partialAt x i).1.2 j = (schedule x.1 j,offset x j) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [step]
    change store (partialAt x i).1.2 i (schedule x.1 i,offset x i) j = _
    by_cases y : j = i
    · subst j; rw [store_same]
    rw [store_other _ _ y]
    exact ih (by omega)

theorem pending (h : j < i) (v : k < extra x.1 j) :
    (partialAt x i).2.2 (offset x j + k) = j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [step]
    change scatter (extra x.1 i) (fun l => offset x i+l)
      (fun _ => i) (partialAt x i).2.2 (offset x j+k) = _
    by_cases y : j = i
    · subst j
      exact scatter_on (dest:=fun l => offset x i+l) (f:=fun _ => i) v
        (fun _ _ _ => rfl)
    have w : j < i := by omega
    have b : offset x j + k < offset x i := by
      have g := monotone x (show j+1 ≤ i from w)
      rw [advance] at g
      omega
    exact (scatter_off (fun _ _ => (b.trans_le (Nat.le_add_right _ _)).ne)).trans (ih w)

theorem number (x : Root F) (k : ℕ) :
    offset x k = x.2 + ∑ i ∈ range k, extra x.1 i := by
  induction k with
  | zero => simp [offset,partialAt,first]; rfl
  | succ k ih => rw [advance,ih,sum_range_succ,add_assoc]

end NR15.Flag.Ordered.Bottom.Pass.Parcel
