import NR15.Root.MdPopFlight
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

variable (a : ι → Pop F) (d : 0 < δ)
  (v : ∀ i, Charge (a i) δ solver C (T i))
include d v


theorem paid_back : Paid F a (fun i => (a i).trip.data) T := by
  have b : Budget T := fun i => (v i).budget
  have f : Fixed F (fun x : Pop F => x.trip) := by unfold trip packBack; circuit
  exact (f.paid a b).seq (Shipment.paid _ d (fun i => (v i).back))

theorem paid_draft : Paid F a (fun i => (a i).draft) T := by
  have b : Budget T := fun i => (v i).budget
  have f : Fixed F (fun x : (Pop F × Scroller F) × Binder F =>
      chooseAt x.1.1.total x.1.1.high x.1.1.low x.1.1.cutoff x.1.1.side x.1.2
        x.1.1.cold x.2 x.1.1.active x.1.1.flags) := by unfold chooseAt; circuit
  have q := (paid_back a d v).fst
  exact ((Paid.input.pair q.fst.fst).pair q.snd).thenFixed f b

theorem paid_chosen : Paid F a (fun i => (a i).chosen solver) T :=
  (paid_draft a d v).seq (Chooser.paid _ d (fun i => (v i).preview))

theorem paid_reveal : Paid F a (fun i => (a i).reveal solver) T := by
  have b : Budget T := fun i => (v i).budget
  have f : Fixed F (fun x : (Pop F × Chooser F) × Mem Bool =>
      unwrap x.1.1.dim x.1.1.total x.1.1.high x.1.1.low x.1.1.cutoff x.1.1.side
        x.1.2.live x.1.1.cold x.1.2.log x.1.1.patch x.2) := by unfold unwrap; circuit
  exact ((Paid.input.pair (paid_draft a d v)).pair (paid_chosen a d v)).thenFixed f b

theorem paid_shown : Paid F a (fun i => (a i).shown solver) T := by
  have b : Budget T := fun i => (v i).budget
  have f : Fixed F (fun x : Pop F => (x.side,x.book₀)) := by circuit
  have p := f.paid a b
  choose j q l J w using fun i => (v i).reveal
  exact (((paid_reveal a d v).pair p.fst).pair p.snd).seq
    (Reopen.paid_result _ d w _ (fun i => (v i).dues))

theorem paid_next : Paid F a (fun i => (a i).next solver) T := by
  have b : Budget T := fun i => (v i).budget
  have f : Fixed F (fun x : Pop F => (x.pairs,x.now)) := by circuit
  have p := f.paid a b
  have k : Fixed F (fun x : Scroller F => x.1.cut) := by circuit
  exact NR15.Marks.pay_replace b p.fst (fun i => (v i).amount)
    (paid_back a d v).snd.fst.fst p.snd (paid_chosen a d v)
    ((paid_shown a d v).fst.thenFixed k b)

theorem paid_signal : Paid F a (fun i => (a i).signal solver) T := by
  have b : Budget T := fun i => (v i).budget
  have f : Fixed F (fun x : Pop F => (x.dim,x.pairs,x.start,x.now)) := by circuit
  have p := f.paid a b
  exact pay_widened b p.fst (fun i => (v i).width) p.snd.fst (fun i => (v i).amount)
    (paid_back a d v).snd.fst.fst p.snd.snd.fst p.snd.snd.snd (paid_chosen a d v)

end Pop
end NR15.Root.Cargo
