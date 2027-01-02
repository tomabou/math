import NR15.Tier.UeCost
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



def Batch.base (B : Batch F) := (B.pairs:ℝ) + Review.cost 0 B.width B.rows 0

theorem Allowed.measure_eq (e : Allowed B) :
    B.measure = B.base + ∑ j ∈ B.run.active, B.run.boundFee j := by
  unfold Batch.measure Batch.hot_charge Batch.base Review.Data.tariff
  rw [e.rows,show B.run.width = B.width from rfl]
  ring

theorem Allowed.measure_height (e : Allowed B) {H : ℕ}
    (h : ∀ j ∈ B.run.active, B.run.height j ≤ H) :
    B.measure ≤ B.base + 60000000*((B.width:ℝ)+1)*((H:ℝ)+1)^3*((logFactor B.width:ℝ)+1)^2 := by
  rw [e.measure_eq]
  exact add_le_add le_rfl (e.ready.total_height h)

theorem Allowed.measure_cap (e : Allowed B) :
    B.measure ≤ B.base +
      60000000*((B.width:ℝ)+1)*((B.cap:ℝ)+1)^3*((logFactor B.width:ℝ)+1)^2 :=
  e.measure_height (fun j h => e.ready.cap h)

theorem Valid.measure_changed [NeZero n] (e : Valid B book α q A c L J V l)
    {W H : ℕ} (u : ∀ j ∈ B.run.active, B.run.cols j ≤ W)
    (h : ∀ j ∈ B.run.active, B.run.height j ≤ H) :
    B.measure ≤ B.base + 120000000*Observed.rate W H*V.card := by
  rw [e.allowed.measure_eq]
  exact add_le_add le_rfl (Review.total_changed u h e.total)

theorem Valid.measure_width [NeZero n] (e : Valid B book α q A c L J V l)
    {W : ℕ} (u : ∀ j ∈ B.run.active, B.run.cols j ≤ W) :
    B.measure ≤ B.base + 120000000*Observed.rate W B.cap*V.card :=
  e.measure_changed u (fun j h => e.allowed.ready.cap h)

end NR53.Branched.Rescan.Renew.Raise
