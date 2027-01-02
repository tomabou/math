import NR15.Root.MdFolioCheckout
import NR15.Root.MdFolioQualify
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


variable {j q len J : ℕ} {j₀ q₀ len₀ J₀ : ι → ℕ}
open NR15.Flag.Panel
variable {m : ℕ} {m₀ : ι → ℕ}


structure Deposited (x : Reopen F) (j q len J m : ℕ) (δ t : ℝ) : Prop
    extends Shipping x j q len J δ t where
  prepared : Tilt.Enabled x.primer x.total x.high x.cutoff m
  readyBill : Tilt.idleFee δ x.total x.high m ≤ t
  postOrder : ∃ ν, Tidy.Order x.wide x.total x.high x.low m q x.shelf.old x.points.1
    x.points.2 x.shelf.board.2.1 ν x.chosen
  postBill : Tidy.bill δ x.total x.high m q ≤ t

variable (a : ι → Reopen F) (d : 0 < δ)
    (u : ∀ i, Deposited (a i) (j₀ i) (q₀ i) (len₀ i) (J₀ i) (m₀ i) δ (T i))
include d u


theorem paid_primer : Paid F a (fun i => (a i).primer) T := by
  have b : Budget T := fun i => (u i).budget
  have g := paid_shelf a d (fun i => (u i).toShipping)
  have r := (paid_script a d (fun i => (u i).toRecovering)).fst
  have k := paid_guide a d (fun i => (u i).toRecovering)
  have y : Fixed F (fun x : Shelf F × Script × Mem ℕ =>
      Pivot.primer x.1 x.2.1.cuts x.2.2) := by unfold Pivot.primer Pivot.starter; circuit
  exact (g.pair (r.pair k)).thenFixed y b

theorem paid_points :
    Paid F (fun i => (a i,m₀ i)) (fun i => (a i).points) T := by
  have b : Budget T := fun i => (u i).budget
  have p := Paid.input (F:=F) (a:=fun i => (a i,m₀ i)) (T:=T)
  have h : Fixed F (fun x : Reopen F => x.high) := by circuit
  have y := (p.fst.seq (paid_primer a d u)).pair ((p.fst.thenFixed h b).pair p.snd)
  exact y.seq ((Tilt.paid_report d (fun i => (u i).prepared)).snd.mono
    (fun i => (u i).readyBill))

theorem paid_sweep :
    Paid F (fun i => (a i,m₀ i)) (fun i => (a i).table) T := by
  have b : Budget T := fun i => (u i).budget
  have p := Paid.input (F:=F) (a:=fun i => (a i,m₀ i)) (T:=T)
  have y : Fixed F (fun x : (Reopen F × ℕ) × Shelf F × Table × Mem ℕ =>
      (onlyTicket x.1.1.wide x.1.1.total x.1.1.high x.1.1.low x.1.2 x.2.1.old x.2.2.1 x.2.2.2
        x.2.1.board.2.1 x.2.1.board.2.2,x.1.1.chosen,false)) := by unfold onlyTicket; circuit
  have g := p.fst.seq (paid_shelf a d (fun i => (u i).toShipping))
  choose ν z using fun i => (u i).postOrder
  exact ((p.pair (g.pair (paid_points a d u))).thenFixed y b).seq
    ((Tidy.paid_sweep d z (fun i => (a i).shelf.board.2.2) (fun _ => false)).mono
      (fun i => (u i).postBill))

theorem paid_output :
    Paid F (fun i => (a i,m₀ i)) (fun i => (a i).output) T := by
  have b : Budget T := fun i => (u i).budget
  have p := Paid.input (F:=F) (a:=fun i => (a i,m₀ i)) (T:=T)
  have g := p.fst.seq (paid_shelf a d (fun i => (u i).toShipping))
  have y : Fixed F (fun x : Shelf F × Grid F × Table × Mem ℕ =>
      wheel x.1 x.2.1 x.2.2.1 x.2.2.2) := by unfold wheel; circuit
  exact ((g.pair ((paid_sweep a d u).pair (paid_points a d u))).thenFixed y b).pair
    (p.fst.seq (paid_pruned a d (fun i => (u i).toShipping) true))



def bond (x : Reopen F) (v : Binder F) : Nested.LogStep F :=
  (v,x.output.1.1.owner,x.output.2)

def Due (x : Reopen F) (v : Binder F) (t : ℝ) :=
  ((Binder.order (x.bond v)).prior.route.1:ℝ) ≤ t ∧
    ((Binder.order (x.bond v)).1.2.1.1:ℝ) ≤ t ∧ (Binder.order (x.bond v)).work ≤ t

theorem paid_result (book₀ : ι → Binder F) (q : ∀ i, (a i).Due (book₀ i) (T i)) :
    Paid F (fun i => ((a i,m₀ i),book₀ i)) (fun i => (a i).result (book₀ i)) T := by
  have b : Budget T := fun i => (u i).budget
  have p := Paid.input (F:=F) (a:=fun i => ((a i,m₀ i),book₀ i)) (T:=T)
  have y := p.fst.seq (paid_output a d u)
  have g : Fixed F (fun x : Scroller F => x.1.owner) := by circuit
  exact y.fst.pair ((p.snd.pair ((y.fst.thenFixed g b).pair y.snd)).seq
    (Binder.pay_modify _ b q))

end NR15.Root.Cargo.Reopen
