import NR15.Exception.Embedded

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w


theorem next_seen : Has κ w (t+1) v ↔ Has κ w t v ∨ val₀ t = v := by
  simp [Has,Nat.le_iff_lt_or_eq,or_and_right,exists_or]

variable (p : Profile n d N H b Q κ m w Z g) (u₀ : Mode n d a l)
include p u₀

theorem untouched (h : ¬ Has κ w t (w x)) (z : t ≤ κ.1) (e : x < a) :
    global κ X t x y = X x y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next_seen,not_or] at h
    have q : entry κ t x = 0 := by
      by_contra r
      exact h.2 (Config.support p u₀ e z r).1
    rw [after,ih h.1 (Nat.le_of_succ_le z),q,zero_mul,add_zero]

theorem streamed (y₁ : y < l) (e : x < a) (t : ℕ) :
    stream n b a l κ m w X t x y =
    if Has κ w t (w x) then global κ X κ.1 x y else X x y := by
  induction t generalizing x with
  | zero => rw [ite_eq_right (by simp [Has])]; rfl
  | succ t ih =>
    let W := stream n b a l κ m w X t
    change stage n b a l κ m w t W x y = _
    by_cases h : w x = val₀ t
    · rw [ite_eq_left (next_seen.mpr (Or.inr h.symm)),stage]
      split
      next y₂ =>
        apply section_in p u₀ _ e h y₁
        intro i u p₀
        exact (ih u).trans (ite_eq_right (by rw [p₀]; exact (lead _ _ _).mp y₂))
      next y₂ =>
        have m₀ := not_not.mp (mt (lead _ _ _).mpr y₂)
        exact (ih e).trans (ite_eq_left (h.symm ▸ m₀))
    have j : Has κ w (t+1) (w x) ↔ Has κ w t (w x) := by
      rw [next_seen,or_iff_left (Ne.symm h)]
    simp only [j,stage]
    split
    · rw [section_out e h]
      exact ih e
    exact ih e

theorem executed (y₁ : y < l) (e : x < a) (X : Grid F) :
    execute n b a l κ m w X x y = global κ X κ.1 x y := by
  rw [execute,streamed p u₀ y₁ e]
  split
  · rfl
  next h => exact (untouched p u₀ h le_rfl e).symm


end NR15.Exception.Crew
