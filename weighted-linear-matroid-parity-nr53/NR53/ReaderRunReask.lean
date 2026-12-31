import NR53.ReaderRunSolve
import NR53.SparsePressSlots
import NR53.RestitchResumed

/-! Apply the sparse reader to the actual stationary request. No symbolic precondition on the contents of the requested book is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Window
open Finset Front Phys Postorder.Split Packing Recovery.Extract Ordinary Substitute.Pool
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {x : Reading F}
  {k : ℕ} {δ : ℝ} {d : Reader F} {T : I → ℝ}

open Restitch

theorem access_sheet (a : Sheet F) (r p : ℕ) (l : Answer) (o : ℕ × ℕ × Bool)
    (h : Slim.Fits (Restart.slotInput a)) :
    Access (requestAt (Restart.resume a).1.1 (Restart.resume a).2 r p l o)
      (Restart.slotInput a) := by
  refine ⟨h,?_,?_,?_⟩ <;>
    simp only [Reading.size,requestAt,Restart.resume,Restart.slotInput,Restart.attach,
      Restart.convert,Restart.surface,Restart.depot,Restart.board,Restart.directory,
      Refill.Fast.ready,Refill.Fast.cache,Refill.Fast.parts,Restart.handed]

end NR53.Branched.Window
