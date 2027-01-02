import NR15.Cut.Engine

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cut

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}

variable {L : Ids}
local notation "φ" => Cut.gather n κ L

local notation "Λ" => orderTag n (Cut.gather n κ L)
local notation "Γ" => orderTag n κ


open NR15.Rudder

def light (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :=
  keep p κ μ cap false false

def coins (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :=
  ∑ k ∈ extant κ μ cap, Volume.clipped p (Old.area n κ k)

theorem clipped (e : ∀ k, f k → outside κ μ cap k) (p : Mouth.Scale) :
    ∑ k ∈ chosenSet κ.1 f, Volume.clipped p (Old.area n κ k) ≤ coins p κ μ cap := by
  apply sum_le_sum_of_subset
  intro k r
  exact mem_filter.mpr (And.imp_right (e _) (mem_filter.mp r))

theorem light_fee (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :
    total n p κ (light p κ μ cap) ≤ coins p κ μ cap := by
  apply le_trans _ (clipped (f:=light p κ μ cap) (fun _ z => z.1) p)
  apply sum_le_sum
  intro k r
  have e := (mem_filter.mp r).2.2
  rw [Volume.clipped]
  exact le_min le_rfl (le_of_not_gt fun h => by simp [h] at e)

theorem dark_fee (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :
    size p κ μ cap * p.2.2 ≤ coins p κ μ cap := by
  apply le_trans _ (clipped (f:=large p κ μ cap) (fun _ z => z.1) p)
  rw [size,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun k r => le_min (large_iff.mp (mem_filter.mp r).2).2.le le_rfl

theorem first_fee (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :
    total n p κ (keep p κ μ cap true false) =
      ∑ k ∈ extant κ μ cap, Mouth.mass p (Old.area n κ k) := by
  have z : keep p κ μ cap true false = outside κ μ cap := by funext k; simp [keep]
  rw [z];rfl

end NR15.Cut
