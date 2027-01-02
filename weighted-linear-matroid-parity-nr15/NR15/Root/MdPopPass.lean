import NR15.Flag.ShuttleKey
import NR15.Root.MdPopBundle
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


abbrev Address (F : Type) := Pitch.Key × ℕ × ℕ × ℕ × ℕ × Bunch F × Mem Bool × Mem Bool

def request (h : Pitch) (i n p r : ℕ) (y : Bunch F) (x j : Mem Bool) : Bundle F :=
  supply n p r h.rows h.N h.H h.a h.b (h.width i) (h.width (i+1)) i y x j

def load (u : Address F) :=
  request (Pitch.ofKey u.1) u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1
    u.2.2.2.2.2.1 u.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2


theorem fixed_load : Fixed F (fun u : Address F => load u) := by
  dsimp only [load,request,supply,popAt,Pitch.ofKey,Pitch.width,Pitch.b]
  circuit

theorem paced_pass (x : ι → Address F) (dt : 0 < δ)
    (v : ∀ i, Ready (load (x i)).1 δ solver C (T i)) :
    Paced F x (fun i => announced (load (x i)) solver) T
      (fun i => logFactor (Pitch.ofKey (x i).1).N) := by
  have b : Budget T := by
    intro i
    obtain ⟨_,pay,cp⟩ := (v i).funds
    exact pay.budget.trans cp
  exact ((fixed_load.paid x b).paced _).seq (paced_announced _ dt v)

end Pop
end NR15.Root.Cargo
