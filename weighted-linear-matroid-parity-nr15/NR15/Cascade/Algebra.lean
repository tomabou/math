import NR15.Cut.Group
import NR15.Cut.Paid
import NR15.Tier.ArPaid
import NR15.Delta.Switch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cascade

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


open NR15.Cut
variable {U : Grid F × Grid F}
local notation "Z₀" => Shoal.charged κ μ
local notation "v₀" => (fun i : Fin n => g i.val)
local notation "Y₀" => setup n d p κ D p₀ m g
local notation "ρ₀" => residual κ μ (v₀)
local notation "R₀" => Hull.response n d H κ D p₀ m


theorem earlier (h : Hull.Given n d N H Q κ D p₀ μ m)
    (w : Uniform κ (v₀)) (u : Handoff.Twin d n K U) :
    Handoff.Twin d n (Repair.transport (ρ₀) K)
      (Rudder.direct (Y₀ true false) (R₀ true U)) := by
  have e := Rudder.transported h w (h.apply true u) p true
  rw [Cut.all,carried] at e
  exact e

def back (κ : Replace.Packet F) (μ : Fin n → Prop) (p : Mouth.Scale)
    (cap : Fin n → ℕ) (G : Matrix (Fin n) (Fin n) F) :=
  drive false (Shoal.charged κ μ) * (drive false (productAt n κ (large p κ μ cap)) *
    (drive false (productAt n κ (light p κ μ cap)) * G))

theorem multiply (h : Reel.Orderly n κ) (p : Mouth.Scale) (μ : Fin n → Prop)
    (cap : Fin n → ℕ) (G : Matrix (Fin n) (Fin n) F) :
    residual κ μ cap * back κ μ p cap G = G := by
  have t (I : ℕ → Prop) : IsUnit (productAt n κ I) :=
    Filtered.unit fun k b _ => h.unit k b
  rw [Root.High.Logbook.residual,Cut.split h p,back,Matrix.mul_assoc,Cut.left_cancel (paid_unit h μ),
    Matrix.mul_assoc,Cut.left_cancel (t _),Cut.left_cancel (t _)]

theorem later (h : Hull.Given n d N H Q κ D p₀ μ m)
    (w : Uniform κ (v₀)) (v : Short H p κ μ (v₀))
    (u : Handoff.Twin d n (Repair.transport G K) U) :
    Handoff.Twin d n (Repair.transport (back κ μ p (v₀) G) K)
      (R₀ false (Cut.reverse (Y₀ false true) H (Rudder.direct (Y₀ false false) U))) := by
  have e := Rudder.transported h w u p false
  have a := h.apply false (Cut.applied h w v e)
  rw [carried,carried,carried] at a
  simpa only [back,Cut.light,Matrix.mul_assoc] using a


end NR15.Cascade
