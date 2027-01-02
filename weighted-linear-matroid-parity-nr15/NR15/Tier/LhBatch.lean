import NR15.Tier.LgArchive
import NR15.Tier.SrBatch
import NR15.Tier.JfMaterial
import NR15.Tier.KcApply

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Raise
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r h d k : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {S : Selection r} {book : Layout p S n} {v : Addr} {X : Tableau F}
  {L : Prices r h} {c : Fin p → ℤ} {J Z Y V : Selection p}
  {α β : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {i j : Fin p} {x : Fin n} {b : Bool}
open Substitute.Pool Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {A : Mat F r p} {l : Answer} {w : Fin p → ℤ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F} {δ : ℝ} {E : ℕ}
variable {B : Batch F}


variable {domain : Review.Data F → Prop} {fees : Review.Data F → ℕ → ℝ}
  {a : ι → Batch F}
variable (nn : ∀ D j, 0 ≤ fees D j)

include nn
variable (iss : Issuer F) (g : HotSolves solver) (s : Review.ComponentPaced solver domain fees)
  (o : ∀ i, domain (a i).run) (ok : ∀ i, Allowed (a i))

include iss g s o ok

theorem hot_paced_archive :
    Paced F a (fun i => Review.archiveAll solver (a i).run)
      (fun i => (a i).hot_charge fees) (fun i => (a i).delay) := by
  apply ((hot_paid_run nn a).paced _).seq
  exact (Review.ComponentPaced.archive iss g nn s o (fun i => (ok i).ready)).mono
    (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _))


end NR53.Branched.Rescan.Renew.Raise
