import NR15.Exception.Dimensions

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


variable (p : Profile n d N H b Q κ m w Z g) (u₀ : Mode n d a l)
include p u₀

theorem size (r₀ : t < κ.1) :
    Kernel.Bounds N H b (count (marksId n w m (val₀ t)))
      (count (axisId a w (val₀ t))) l (count (timesId a κ w (val₀ t))) := by
  rw [Config.label p r₀,marked p,local_axes p (Config.side p u₀).1]
  refine ⟨p.pos,p.nonempty t r₀,p.limit,p.rank,(Config.side p u₀).2.1.trans p.width,
    ?_,?_,count_times _ p _⟩
  · rcases u₀ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [mul_comm]
      exact Nat.mul_le_mul (p.width.trans (Nat.le_mul_of_pos_left _ (by decide))) (p.black t r₀)
    exact (Nat.mul_le_mul_left _ p.height).trans (p.total t r₀)
  have b₀ := Nat.mul_le_mul p.limit p.limit
  have y : owners g a (g (tip t)) ⊆ owners g n (g (tip t)) := by
    intro x e
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.1,x.isLt⟩
  exact (Nat.mul_le_mul (card_le_card y) b₀).trans (p.total t r₀)


end NR15.Exception.Crew
