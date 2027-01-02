import NR15.Flag.RTDiscard
import NR15.Root.MdGuided
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {Z J : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "Γ" => orderTag n κ


def Crowded (κ : Replace.Packet F) (Z : Finset (Fin n)) (g : Fin n → Fin n) (c : ℕ) : Prop :=
  ∃ bad : Finset ℕ,
    (∀ i, (bad.filter (fun j => g (Old.pin n κ j) = i)).card ≤
      c * (Z.filter (fun j => g j = i)).card ^ 3) ∧
    ∀ i ∈ Z, ∀ J ⊆ Z, i ∈ J → ∀ v : ℤ,
      (((range κ.1 \ bad).filter fun j => Z.filter ((orderTag n κ).zone j) = J ∧
        v ∈ NR15.Flag.RT.levels (orderTag n κ) i j).card ≤ 4)


end NR15.Exception
