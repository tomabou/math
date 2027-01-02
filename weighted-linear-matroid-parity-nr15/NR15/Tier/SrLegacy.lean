import NR15.Tier.SrRun

/-! An implementation of the changed-component service by the existing
wide repair. Its black count is the actual count of each owner. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}

variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

variable {a₀ : ι → Cursor F} {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}

namespace Data

def standard (E : ℕ) (D : Data F) (j : ℕ) :=
  Sparse.volume E (D.cols j) (D.height j)

theorem standard_nonneg (E : ℕ) (D : Data F) (j : ℕ) : 0 ≤ standard E D j :=
  (show 0 ≤ (D.cols j:ℝ)+1 by positivity).trans (Sparse.amount_le ..)

theorem standard_eq (E : ℕ) (D : Data F) (j : ℕ) :
    standard E D j = ((D.cols j:ℝ)+1) * weight E (D.cols j) (D.height j) := by
  unfold standard Sparse.volume Observed.tariff rate weight
  ring

end Data

theorem legacy {E : ℕ}
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (r : δ ≤ 1/2) (g : Solves solver) :
    ComponentPaced solver domain (Data.standard E) := by
  intro A a _ h
  have b (i) := ((h i).1.1.trace (h i).1.2 issuer g).1
  apply ((Cursor.base_gather (fun i => (h i).1)).mono
    (fun i => Cursor.base_le (Data.standard_nonneg E) (a i))).seq
  refine ((Sparse.loop v d r b).mono (fun i => Data.fee_le (fees:=Data.standard E (a i).1)
    (h i).mem)).cap ?_
  intro i
  exact logFactor_mono (Nat.mul_le_mul_left 20
    (Nat.add_le_add_right ((a i).1.column_bound _) _))

theorem ComponentPaced.run (iss : Issuer F) (g : HotSolves solver)
    (w : ∀ D j, 0 ≤ fees D j) (s : ComponentPaced solver domain fees)
    {a : ι → Data F} (h : ∀ i, domain (a i)) (z : ∀ i, Ready (a i)) :
    Paced F a (fun i => hot_output solver (a i)) (fun i => (a i).tariff (fees (a i)))
      (fun i => (a i).depth) := by
  let X := {D : Data F // domain D ∧ Ready D}
  exact (hot_paced (a:=fun i : X => i.val) iss g w s (fun i => i.property.1)
    (fun i => i.property.2)).pull (fun i => ⟨a i,h i,z i⟩)

end NR53.Repair.Actual.Forest.Review
