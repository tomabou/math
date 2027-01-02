import NR15.Tier.RaWindow
import NR15.Tier.RhOrder
import NR15.Tier.RkTotal
import NR15.Tier.SeStepper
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


def groupStep (κ : Replace.Packet F) (w : Mem ℤ) (s : Ids)
    (H a b t : ℕ) (e : Bool) (X : Grid F) :=
  if decide (0 < s.1) then ray κ w s H a b t e X else X

def execute (κ : Replace.Packet F) (w : Mem ℤ) (y : Schedule) (H a b : ℕ)
    (e : Bool) (q : ℕ) (X : Grid F) := repeatMotion e κ.1
  (fun t => groupStep κ w (selected κ y q t) H a b t e) X

structure Certified (κ : Replace.Packet F) (w : Mem ℤ) (s : Ids)
    (H a b t N D : ℕ) (e : Bool) (X : Grid F) : Prop where
  fits : Shear.Fits (frame κ w s H a b e X) N 4 D
  closed : Compact.Closed (directory κ a t) (frame κ w s H a b e X)

namespace Engine
variable (h : Engine n d N H Q κ μ m) (z : Labels n κ μ y)
  (j : Profile n d a b) (g : 0 < a)
include h z j g

theorem panel : Panel n d a κ (slots₀) := by
  refine ⟨g,j.rows,j.kind,?_,?_⟩
  · exact fun _ e => (mem_piece.mp (z.inside e)).1
  exact fun _ e => h.proper (mem_piece.mp (z.inside e)).1

omit j g in
theorem enclosed : ∀ o < (slots₀).1, Old.area n κ ((slots₀).2 o) ⊆ Old.area n κ t := by
  intro o e
  obtain ⟨u₀,f⟩ := mem_piece.mp (z.inside e)
  have i := z.includeZone _ u₀
  rwa [f.2] at i

theorem certify (q₀ : 0 < (slots₀).1) :
    Certified κ (times κ y) (slots₀) H a b t N (debt n κ y q t) e X := by
  obtain ⟨_,w₀⟩ := h.sight
  have p := h.panel (q:=q) (t:=t) z j g
  refine ⟨?_,p.closed (h.enclosed z)⟩
  exact w₀.fits (p.orientation (h.rope z)) h.positive (h.within z q₀)
    (j.thin.trans h.rank) (j.cols.trans h.cols) (j.rows.trans h.cols)

theorem group (v : Table a b K X) :
    Table a b (drive e (sectionMatrix n κ y q t) * K)
      (groupStep κ (times κ y) (slots₀) H a b t e X) := by
  unfold groupStep
  split
  · next f =>
      have u₀ := h.certify (q:=q) (t:=t) (X:=X) (e:=e) z j g (of_decide_eq_true f)
      exact (h.panel z j g).sent v (h.enclosed z) u₀.fits
  next f =>
    have q₁ : (slots₀).1 = 0 := Nat.eq_zero_of_not_pos (fun a => f (decide_eq_true a))
    simpa [sectionMatrix,series,q₁,drive] using v

theorem execution (v : Table a b K X) :
    Table a b (drive e (stripMatrix n κ y q) * K)
      (execute κ (times κ y) y H a b e q X) := by
  exact repeat_correct v fun _ _ _ _ p => h.group z j g p

end Engine
end NR15.Spur

