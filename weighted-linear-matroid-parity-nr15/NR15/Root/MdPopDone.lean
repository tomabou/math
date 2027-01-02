import NR15.Root.MdPopData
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


theorem paid_send : Paid F a (fun i => (a i).send solver) T := by
  have b : Budget T := fun i => (v i).budget
  have f : Fixed F (fun x : (Pop F × Scroller F × Binder F) × NR15.Flag.Macro.Migrate.EntryData F × Mem Bool =>
    dispatchAt x.1.1.dim x.1.1.lights x.1.1.total x.1.1.high x.1.1.low x.1.1.cutoff
      x.1.1.side x.1.2.1 x.1.2.2 x.1.1.rank x.2.1 x.2.2) := by
    unfold dispatchAt; circuit
  exact ((Paid.input.pair (paid_shown a d v)).pair
    ((paid_back a d v).snd.fst.pair (paid_signal a d v))).thenFixed f b

theorem paid_forward : Paid F a (fun i => ((a i).send solver).data) T :=
  (paid_send a d v).seq (Dispatch.paid _ d (fun i => (v i).forward))

theorem paid_coords : Paid F a (fun i => (a i).coords solver) T := by
  have b : Budget T := fun i => (v i).budget
  have p := (paid_back a d v).snd.snd.snd
  have q := (paid_forward a d v).snd.snd
  have n := (show Fixed F (fun x : Pop F => x.dim) by circuit).paid a b
  exact (n.pair (p.fst.pair (p.snd.pair q))).seq
    (paid_compose _ _ _ _ _ b (fun i => (v i).width))

theorem paid : Paid F a (fun i => (a i).data solver) T :=
  (paid_forward a d v).pair
    ((paid_coords a d v).pair ((paid_next a d v).pair (paid_chosen a d v)))

end Pop
end NR15.Root.Cargo
