import NR15.Root.MdPopDone
import NR15.Flag.RatesFare
import NR15.Flag.RatesThaw
import NR15.Root.MdFolioRaw
import NR15.Root.MdFileDues
import NR15.Roll.Done
import NR15.Root.MdTrial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Nested NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open NR53.Repair.Actual.Middle.Veil.Prefixes
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {t : ℝ} {C : ℕ} {solver : NR53.Recovery.Book.Solver F}

open NR53.Recovery.Mid.Fir

open NR15.Flag.StaticCost
variable {n N H a M d j r B J q l m : ℕ} {t' : ℝ}


theorem Reopen.Fare.mono (u : Reopen.Fare δ n N H a M j q d r J m t) (f : t ≤ t') :
    Reopen.Fare δ n N H a M j q d r J m t' :=
  ⟨u.books.trans f,u.dues.trans f,u.amount.trans f,u.forward.trans f,u.second.trans f,
    u.coldFee.trans f,u.wideFee.trans f,u.rank.trans f,u.panel,u.pivotBill.trans f,
    u.readyBill.trans f,u.postBill.trans f⟩

def opening (δ : ℝ) (N H M j B d : ℕ) := 3 * envelope δ N H (M+j) B d

theorem opening_le (dt : 0 < δ) : envelope δ N H (M+j) B d ≤ opening δ N H M j B d :=
  le_mul_of_one_le_left (envelope_nonneg dt) (by norm_num)

theorem opening_more (dt : 0 < δ) : envelope δ N H M B d ≤ opening δ N H M j B d :=
  (envelope_mono dt (Nat.le_add_right M j) le_rfl le_rfl).trans (opening_le dt)

theorem opening_groups (dt : 0 < δ) (q : B ≤ H) (p : r ≤ 2*H*M) :
    envelope δ N H M B (d+r) ≤ opening δ N H M j B d := by
  have b : (B:ℝ) ≤ H := Nat.cast_le.mpr q
  have r₀ : (r:ℝ) ≤ 2*H*M := by exact_mod_cast p
  have g := mul_le_mul b r₀ (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg (α:=ℝ) H)
  have y := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) N)
  have c : 0 ≤ coeff δ := zero_le_one.trans (NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt)
  unfold opening envelope linear
  rw [mul_left_comm 3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_left_comm 3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  linarith [show 0 ≤ (N:ℝ)*H*H*j by positivity, show 0 ≤ (N:ℝ)*B*d by positivity]

theorem opening_paid {x : ι → Pop F} {scores : ι → ℝ}
    (dt : 0 < δ)
    (c : ∀ i, Pop.Charge (x i) δ solver C (3*scores i)) :
    Paid F x (fun i => (x i).data solver) scores :=
  (Pop.paid x dt c).grow 3 (fun _ => by norm_num)

end NR15.Root.Cargo
