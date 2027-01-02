import NR15.Exception.MapFew
import NR15.Exception.JobSize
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

variable {n₀ d₀ N₀ H₀ Q₀ b₀ a₀ l₀ k₀ t₀ v₀ : ι → ℕ}
  {f : ι → Replace.Packet F} {m₀ : ι → Mem Bool} {w₀ : ι → Mem ℕ}
  {X₀ Y₀ : ι → Grid F} {R₀ D₀ : ι → Directory}
  {Z₀ : Type} {z₀ : ι → Z₀}


def Fits (n d N H b Q a l : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) :=
  ∃ (_ : NeZero n), ∃ Z g, Profile n d N H b Q κ m w Z g ∧ Mode n d a l

def paidMarks (n : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (t : ℕ) :=
  count (marksId n w m (group κ w t))

def charge (δ : ℝ) (N H b : ℕ) (n : ℕ) (κ : Replace.Packet F)
    (m : Mem Bool) (w : Mem ℕ) (t : ℕ) :=
  (N:ℝ) + if first κ w t then Kernel.bill δ N H b (paidMarks n κ m w t) else 0

namespace Fits
variable (u₀ : Fits n d N H b Q a l κ m w)
include u₀

omit [NeZero n] in
theorem limits : 0 < N ∧ n ≤ N ∧ a ≤ N ∧ κ.1 ≤ N ∧ 0 < H := by
  obtain ⟨_,_,_,p,u⟩ := u₀
  exact ⟨(NeZero.pos n).trans_le p.width,p.width,(Config.side p u).1.trans p.width,
    p.length.trans p.rank,p.pos.trans_le p.limit⟩

omit [NeZero n] in
theorem enough (δ : ℝ) (t : ℕ) : (N:ℝ) ≤ charge δ N H b n κ m w t := by
  unfold charge Kernel.bill
  apply le_add_of_nonneg_right
  split <;> positivity

omit [NeZero n] in
theorem pos (δ : ℝ) (t : ℕ) : 1 ≤ charge δ N H b n κ m w t :=
  (Nat.one_le_cast.mpr u₀.limits.1).trans (u₀.enough ..)

omit [NeZero n] in
theorem facts (e : t < κ.1) :
    Kernel.Bounds N H b (paidMarks n κ m w t)
        (count (axisId a w (val₀ t))) l (count (timesId a κ w (val₀ t))) ∧
    Kernel.Few (paidMarks n κ m w t)
        (count (axisId a w (val₀ t))) (count (timesId a κ w (val₀ t)))
        (coeff κ (axisId a w (val₀ t)) (timesId a κ w (val₀ t))) := by
  obtain ⟨_,_,_,p,u⟩ := u₀
  exact ⟨size p u e,few p u e⟩

end Fits


end NR15.Exception.Crew
