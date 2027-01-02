import NR15.Survey.Mapping

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


open NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Repair NR15.Ridge
variable {z : Cabinet F} {D : Tableau F} {u : ℕ → ℕ} {scale : Mouth.Scale}
  {L : List (Stroke F n)} {Z : List (Fin n)} {E : Finset ℕ}


theorem trimmed (e : Reduce.Peel.Trace n (slips z) (prior n z D).2) :
    ∃ u, Extracted n (slips z) (pressed n z D).2.1 u := by
  obtain ⟨u,r⟩ := extracted e
  exact ⟨u,Extracted.refresh (job := stageJob n (prior n z D).1 (prior n z D).2) ⟨r.bound,r.same,r.order⟩⟩


end NR15.Root.High.Logbook
