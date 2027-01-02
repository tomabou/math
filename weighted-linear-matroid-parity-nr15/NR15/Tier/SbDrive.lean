import NR15.Tier.RcHeaders
import NR15.Tier.SaMotion
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}

variable {e : Bool} {X Y : Grid F}
open NR53.Skew NR15.Handoff


def gain (e : Bool) (c : F) := if e then c else -c

def raw (κ : Replace.Packet F) (k i : ℕ) :=
  if decide (i = point κ k) then 0 else κ.2.2 k i

def anchor (κ : Replace.Packet F) (a k : ℕ) :=
  if decide (point κ k < a) then point κ k else 0

theorem gain_zero (e : Bool) : gain e (0:F) = 0 := by simp [gain]

theorem flip_change {x : Fin n → F} (h : x i = 0) (e : Bool) :
    drive e (changeAt i x) = changeAt i (fun j => gain e (x j)) := by
  cases e
  · change (changeAt i x)⁻¹ = changeAt i (-x)
    apply Matrix.inv_eq_left_inv
    rw [change_comp _ _ h];simp
  rfl

theorem linear (s : Fin n) (x : Fin n → F) (K : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (changeAt s x * K) i j = K i j + x i * K s j := by
  rw [changeAt,Matrix.add_mul,Matrix.one_mul,Matrix.vecMulVec_mul]
  simp [Matrix.vecMulVec_apply]

namespace Proper
variable (p : Proper n d κ k)
include p

theorem point_eq : point κ k = (Old.pin n κ k).val := p.addr

variable (valid : k < κ.1)
include valid
theorem raw_eq (i : Fin n) : raw κ k i.val = Old.delta n κ k i := by
  rw [raw,p.point_eq]
  by_cases h : i = Old.pin n κ k
  · subst i;simpa using p.diag.symm
  have r : (orderTag n κ).col k i = κ.2.2 k i.val := rectangle_in _ valid i.isLt
  rw [ite_eq_right (by simpa using (show i.val ≠ (Old.pin n κ k).val from fun t => h (Fin.ext t))),Old.delta,offset,r]
  simp [axis,Ne.symm h]


theorem gain_eq (e : Bool) (i : Fin n) :
    gain e (raw κ k i.val) = gain e (Old.delta n κ k i) := by rw [p.raw_eq valid]

theorem gain_ne (w : gain e (raw κ k i.val) ≠ 0) : Old.delta n κ k i ≠ 0 :=
  fun h => w (by rw [p.raw_eq valid,h,gain_zero])

theorem action (e : Bool) (K : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (drive e (Reel.step n κ k) * K) i j =
      K i j + gain e (raw κ k i.val) * K (Old.pin n κ k) j := by
  rw [Reel.step,flip_change p.diag,linear,p.gain_eq valid]

theorem active (w : gain e (raw κ k i.val) ≠ 0) :
    (orderTag n κ).col k i ≠ 0 := by
  by_cases h : i = Old.pin n κ k
  · exact False.elim (p.gain_ne valid w (h ▸ p.diag))
  intro w₁
  apply p.gain_ne valid w
  rw [Old.delta,offset,w₁]
  simp [axis,Ne.symm h]

theorem retained (b₀ : a = n ∨ a = d) (i₁ : i.val < a)
    (w : gain e (raw κ k i.val) ≠ 0) : (Old.pin n κ k).val < a := by
  rcases b₀ with rfl|rfl
  · exact Fin.isLt _
  exact (p.color _ (p.gain_ne valid w)).mp i₁

end Proper
end NR15.Spur

