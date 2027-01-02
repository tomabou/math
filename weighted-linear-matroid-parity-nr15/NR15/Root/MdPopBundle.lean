import NR15.Root.MdPopReady
import NR15.Split.Working
import NR15.Flag.StackPool
import NR15.Stairs.Costs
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

open NR15.Stairs
namespace Pop

open NR15.Payments

abbrev Bundle (F : Type) := Pop F × ℕ × Deck F × Mem ℕ

def supply (n p r d N H a b L M i : ℕ) (y : Bunch F) (x j : Mem Bool) : Bundle F :=
  (popAt n p r d N H a b L M y.1 (y.2.1 i) x j,i,y.2)

def output (x : Bundle F) (solver : NR53.Recovery.Book.Solver F) : Bunch F :=
  ((x.1.returned solver),spin x.1.dim (x.2.1+1) x.2.2.1 (x.1.coords solver),
    NR15.Payments.Stack.pop x.2.2.2 x.2.1)

def announced (x : Bundle F) (solver : NR53.Recovery.Book.Solver F) :=
  (output x solver, x.1.next solver, x.1.chosen solver)


theorem paced_announced (x : ι → Bundle F) (dt : 0 < δ)
    (v : ∀ i, Ready (x i).1 δ solver C (T i)) :
    Paced F x (fun i => announced (x i) solver) T (fun i => logFactor (x i).1.total) := by
  choose u pay cp using fun i => (v i).funds
  have b : Budget T := fun i => (pay i).budget.trans (cp i)
  let Q := fun i => logFactor (x i).1.total
  have do₀ := (Paced.input (F:=F) (a:=x) (T:=T) (Q:=Q)).fst.seq (paced _ dt v)
  have p : Fixed F (fun a : Bundle F => (a.1.dim,a.2.1+1,a.2.2.1)) := by circuit
  have q : Fixed F (fun a : Bundle F => NR15.Payments.Stack.pop a.2.2.2 a.2.1) := by
    unfold NR15.Payments.Stack.pop NR15.Payments.Stack.push
    circuit
  have d := (p.paid x b).paced Q
  have k := d.fst.pair (d.snd.fst.pair (d.snd.snd.pair do₀.snd.fst))
  have z := k.seq ((paid_spin _ b (fun i => (pay i).width.trans (cp i))).paced Q)
  exact (do₀.fst.pair (z.pair ((q.paid x b).paced Q))).pair do₀.snd.snd

end Pop
end NR15.Root.Cargo
