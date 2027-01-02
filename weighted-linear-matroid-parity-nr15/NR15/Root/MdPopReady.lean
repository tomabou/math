import NR15.Root.MdPopDone
import NR15.Root.MdPopStation
import NR15.Flag.MacroReady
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

open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR15.Stairs
namespace Pop
variable (o : Pop F) (solver₁ : NR53.Recovery.Book.Solver F)


abbrev platform : Platform F := (o.send solver₁).next

def returned : Live F :=
  ((o.platform solver₁).station o.dim o.lights o.total o.high o.low,
    (o.send solver₁).archive,(o.platform solver₁).side)

def exit := (o.returned solver₁,o.coords solver₁,o.next solver₁,o.chosen solver₁)

structure Ready (o : Pop F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F) (C : ℕ)
    (fee : ℝ) : Prop where
  funds : ∃ t, Charge o δ solver C t ∧ t ≤ fee
  last : ∃ q b t ν,
    (o.platform solver).credit o.dim o.lights o.total o.high o.side o.low q b t ν ∧
    NR15.Flag.Macro.charge δ o.total o.high o.side q ≤ fee

def machine (y : Pop F × Platform F) :=
  NR15.Flag.Macro.input y.1.dim y.1.lights y.1.total y.1.high y.1.side y.1.low
    y.2.marks y.2.tape.1 y.2.preview y.2.tape.1.board.2.2 y.2.tape.2.1 y.2.tape.2.2
    y.2.address y.2.signs₁ y.2.labels

theorem machine_fixed : Fixed F (machine (F:=F)) := by
  unfold machine NR15.Flag.Macro.input NR15.Flag.Rail.pack NR15.Flag.Glass.ingress
  circuit

variable (a : ι → Pop F) (dt : 0 < δ)
  (v : ∀ i, Ready (a i) δ solver C (T i))
include dt v

theorem paced_live : Paced F a (fun i => (a i).returned solver) T
    (fun i => logFactor (a i).total) := by
  choose R pay cp using fun i => (v i).funds
  have b : Budget T := fun i => (pay i).budget.trans (cp i)
  let Q := fun i => logFactor (a i).total
  have p := ((paid_forward a dt pay).mono cp).paced Q
  have m := (Paced.input.pair p.fst).thenFixed machine_fixed b
  choose q z t ν c cost using fun i => (v i).last
  have run := NR15.Flag.Macro.paced_station dt c
    (fun i => ((a i).platform solver).tape.1.board.2.2)
  exact (m.seq (run.mono cost)).fst.pair (p.snd.fst.pair p.fst.snd)

theorem paced : Paced F a (fun i => (a i).exit solver) T
    (fun i => logFactor (a i).total) := by
  choose R pay cp using fun i => (v i).funds
  exact (paced_live a dt v).pair ((((paid a dt pay).mono cp).paced _).snd)

end Pop
end NR15.Root.Cargo
