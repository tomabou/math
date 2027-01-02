import NR15.Root.MdFolioLedger
import NR15.Root.MdFolioReading
import NR53.WideLabShortCollect
import NR53.WideLabPostGuide
import NR15.Root.MdFolioRaw
import NR15.Root.MdFileDues
import NR15.Roll.Done
import NR15.Root.MdTrial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace NR15.Root.Cargo.Reopen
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
    {t : ℝ} {x : Reopen F}

open NR53.Replace NR53.Replace.Partial NR53.Replace.Adaptive
open NR53.Branched.Reduce NR53.Wedge.Spin.Deferred.Ledger.Pack
open NR53.Postorder.Split.Pages
open NR53.Contacts.Remap.Runs
variable {h k i : ℕ} {s : Script} {v : Call F}



variable {j q len : ℕ} {j₀ q₀ len₀ : ι → ℕ}

variable (a : ι → Reopen F) (d : 0 < δ)
    (u : ∀ i, Recovering (a i) (j₀ i) (q₀ i) (len₀ i) δ (T i))
include d u


def emptyTest (x : Reopen F) := decide (x.plan.cuts.1 = 0)

theorem paid_empty : Paid F a (fun i => (a i).emptyTest) T := by
  let z := Fixed.var (F:=F) (X:=Script × Grid F)
  exact (paid_script a d u).thenFixed (z.fst.fst.snd.fst.fst.eq (.num 0)) (fun i => (u i).budget)

theorem paid_log : Paid F a (fun i => (a i).plan.log (a i).answer) T := by
  have b : Budget T := fun i => (u i).budget
  let zero := Fixed.lit (F:=F) (X:=Reopen F) 0
  let f := ((Fixed.num 0).pair zero.empty).empty.pair ((Fixed.int 0).pair zero).empty.empty
  refine Paid.choose (b:=fun _ => ((fun _ => (0,fun _ => 0)), fun _ _ => (0,0)))
    (d:=fun i => Delayed.written ((a i).plan.task (a i).answer)) b
    (paid_empty a d u) (f.paid _ (fun i => b i)) ?_
  exact paid_written _ d (fun i => u i) (fun i => Nat.pos_of_ne_zero
    (of_decide_eq_false i.property))

theorem paid_unpack : Paid F a (fun i => (a i).plan.unpack (a i).answer) T := by
  have b : Budget T := fun i => (u i).budget
  refine Paid.choose (b:=fun i => (a i).plan.dry F)
    (d:=fun i => (a i).plan.restore (Delayed.written ((a i).plan.task (a i).answer)))
    b (paid_empty a d u) ?_ ?_
  · exact (paid_script (fun i : {i // (a i).emptyTest = true} => a i.val) d (fun i => u i.val)).seq (Script.paid_dry _ (fun i => b i))
  · let J := {i // (a i).emptyTest = false}
    let z := fun i : J => a i.val
    have p := paid_written z d (fun i => u i.val)
      (fun i => Nat.pos_of_ne_zero (of_decide_eq_false i.property))
    exact ((paid_script z d (fun i => u i.val)).fst.pair p).seq
      (Script.paid_restore _ (fun i => b i.val) (fun i => (u i.val).masks)
        (fun i => (u i.val).cells))

theorem paid_guide : Paid F a (fun i => (a i).plan.addresses (a i).answer) T := by
  have b : Budget T := fun i => (u i).budget
  have y := ((paid_script a d u).fst.pair (paid_log a d u)).seq
    (Script.paid_plan _ b (fun i => (Script.enough (a i).plan).2.1.trans (u i).masks))
  exact y.seq ((Pages.Compressed.paid_guide _).mono (fun i => by
    change ((a i).plan.count:ℝ)+1+((↑((a i).plan.cuts.1*(a i).plan.width):ℝ)) *
      (logFactor (a i).plan.count:ℝ) ≤ T i
    rw [Nat.cast_mul]
    exact (u i).cells))

end NR15.Root.Cargo.Reopen
