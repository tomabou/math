import NR15.Exception.MapVisits
import NR15.Exception.MapBad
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

theorem for_label (e : v = i.val) :
    Kernel.Few (quantity Z g i) (count (ars)) (count (ts)) (coeff κ (ars) (ts)) := by
  obtain ⟨bad,bound,r⟩ := p.sparse
  refine ⟨localBad (ts) bad,by rw [e]; exact bad_cap p bound a i,?_⟩
  rw [Kernel.total_weight]
  let s₁ := count (ts)
  let r₁ := count (ars)
  let f := pivots κ (ars) (ts)
  let k₁ := quantity Z g i
  calc
    _ ≤ ∑ x ∈ range r₁, (locally s₁ f x + 1) * (k₁*4) := by
      refine sum_le_sum fun x w₀ => ?_
      have x₀ := mem_range.mp w₀
      obtain ⟨u,h⟩ := axis_valid x₀
      let j : Fin n := ⟨row (ars) x,u.trans_le (Config.side p u₀).1⟩
      have b₀ : g j = i := Fin.ext ((p.map j).symm.trans (h.trans e))
      have y := r j
      rw [b₀] at y
      exact (row_bound p x₀ (i:=j) rfl bad).trans (y.trans
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ (visit_bound p x₀ (i:=j) rfl))))
    _ ≤ (s₁+r₁)*(k₁*4) := by
      rw [←sum_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (sum_local _ _ _) _)
    _ = _ := by unfold k₁ s₁ r₁; ring

theorem few (r₀ : t < κ.1) :
    Kernel.Few (count (marksId n w m (val₀ t)))
      (count (axisId a w (val₀ t))) (count (timesId a κ w (val₀ t)))
      (coeff κ (axisId a w (val₀ t)) (timesId a κ w (val₀ t))) := by
  rw [Config.label p r₀,marked p]
  exact for_label p u₀ rfl


end NR15.Exception.Crew
