import NR15.Rudder.Direct
import NR15.Tier.SgFinal
import NR53.TieLabGlueInterval
import NR15.SweepScan.Scale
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
local notation "Γ" => orderTag n κ


def gather (n : ℕ) (κ : Replace.Packet F) (L : Ids) : Replace.Packet F :=
  (L.1,(n,tab (0,fun _ => 0,0,0,fun _ => false) L.1 (fun k => κ.2.1.2 (L.2 k))),
     tab (fun _ => 0) L.1 (fun k => κ.2.2 (L.2 k)))

theorem header (w : k < L.1) : (gather n κ L).2.1.2 k = κ.2.1.2 (L.2 k) :=
  tab_in (0,fun _ => 0,0,0,fun _ => false) (fun k => κ.2.1.2 (L.2 k)) w

theorem area (w : k < L.1) : Old.area n (gather n κ L) k = Old.area n κ (L.2 k) := by
  ext i
  change ((gather n κ L).2.1.2 k).2.2.2.2 i.val = true ↔ _
  rw [header w];rfl

theorem pin (w : k < L.1) : Old.pin n (gather n κ L) k = Old.pin n κ (L.2 k) := by
  simp only [Old.pin,header w]

theorem column (w : k < L.1) (b : L.2 k < κ.1) :
    (orderTag n (gather n κ L)).col k = (orderTag n κ).col (L.2 k) := by
  funext i
  change rectangle L.1 n (gather n κ L).2.2 k i.val =
    rectangle κ.1 n κ.2.2 (L.2 k) i.val
  rw [rectangle_in _ w i.isLt,rectangle_in _ b i.isLt]
  exact congrFun (tab_in (fun _ => (0:F)) (fun k => κ.2.2 (L.2 k)) w) i.val


end NR15.Cut
