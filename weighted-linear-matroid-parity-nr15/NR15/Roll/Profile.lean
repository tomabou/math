import NR15.Root.MdWindowHalf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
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

variable {s : Ids} {w : Mem ℤ}
local notation "χ₀" => frame κ w s H a b e X
local notation "iAt" => cursor s e

local notation "slots₀" => selected κ y q t



structure WideProfile (n d H a b : ℕ) : Prop where
  kind : a = n ∨ a = d
  cols : b ≤ n
  rows : a ≤ n
  thin : min b a ≤ H * H

namespace Engine
variable (h : Engine n d N H Q κ μ m)
include h

theorem wide_desk (j : WideProfile n d H a b) : a*b ≤ N*(H*H) := by
  rcases min_le_iff.mp j.thin with l|l
  · exact Nat.mul_le_mul (j.rows.trans h.cols) l
  rw [mul_comm]
  exact Nat.mul_le_mul (j.cols.trans h.cols) l

section
variable (z : Labels n κ μ y)
  (j : WideProfile n d H a b) (g : 0 < a)
include z j g

theorem wide_panel : Panel n d a κ (slots₀) := by
  refine ⟨g,j.rows,j.kind,?_,?_⟩
  · exact fun _ e => (mem_piece.mp (z.inside e)).1
  exact fun _ e => h.proper (mem_piece.mp (z.inside e)).1

theorem wide_certify (q₀ : 0 < (slots₀).1) :
    Certified κ (times κ y) (slots₀) H a b t N (debt n κ y q t) e X := by
  obtain ⟨_,w₀⟩ := h.sight
  have p := h.wide_panel (q:=q) (t:=t) z j g
  refine ⟨?_,p.closed (h.enclosed z)⟩
  exact w₀.fits (p.orientation (h.rope z)) h.positive (h.within z q₀)
    j.thin (j.cols.trans h.cols) (j.rows.trans h.cols)

theorem wide_group (v : Table a b K X) :
    Table a b (drive e (sectionMatrix n κ y q t) * K)
      (groupStep κ (times κ y) (slots₀) H a b t e X) := by
  unfold groupStep
  split
  · next f =>
      have u₀ := h.wide_certify (q:=q) (t:=t) (X:=X) (e:=e) z j g (of_decide_eq_true f)
      exact (h.wide_panel z j g).sent v (h.enclosed z) u₀.fits
  next f =>
    have q₁ : (slots₀).1 = 0 := Nat.eq_zero_of_not_pos (fun a => f (decide_eq_true a))
    simpa [sectionMatrix,series,q₁,drive] using v

theorem wide_execution (v : Table a b K X) :
    Table a b (drive e (stripMatrix n κ y q) * K)
      (execute κ (times κ y) y H a b e q X) := by
  exact repeat_correct v fun _ _ _ _ p => h.wide_group z j g p


end
theorem wide_sweep_ok (z : Labels n κ μ y) (j : WideProfile n d H a b) (i : Table a b K X) :
    Table a b (drive e (Shoal.charged κ μ) * K)
      (sweep n a b H κ y (times κ y) e X) := by
  unfold sweep
  split
  · next g =>
      rw [h.arranged z]
      exact repeat_correct i fun _ _ _ _ p => h.wide_execution z j (of_decide_eq_true g) p
  next p =>
    intro i _ r _
    exact False.elim (p (decide_eq_true (Nat.zero_lt_of_lt r)))


end Engine
end NR15.Spur
