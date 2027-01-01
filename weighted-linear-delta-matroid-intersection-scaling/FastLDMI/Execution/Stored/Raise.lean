import FastLDMI.Execution.Stored.Band

/-! # The high branch uses exactly the selected extra payload -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {K : Type} {m i : ℕ}
variable [Field K]
open Global.Cache Roster
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

variable [DecidableEq K] {p : Bank m i K} {b : Book p} {f : Roster.Action m i K}

variable {Γ Δ Θ A B C : Type} {h : Matches b f} {l k : Listing.ProgramList b}
open Boundary (Script Tape)
local notation "Rows" => Tips m i
local notation "Cols" => Fin i
local notation "MemT" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Req" => Request Rows (Fin m)

namespace Honors
variable (r : Console.Arg m i K Γ (Raw.Page m i K)) (t : Console.Arg m i K Γ (HeapTree (Entry.Code.width m i) m))
    (s : Console.Arg m i K Γ (Finset (Fin m))) (x : Γ)
    (f₀ : Console.Arg m i K Γ (Fin m → ℕ)) (δ : Console.Arg m i K Γ ((Tips m i) → ℤ))

theorem high (e : Console.Arg m i K Γ (Extra Rows Cols K)) (a : P (e.val x).2) :
    Honors h P Q (Console.high r t s e f₀ δ) x := by
  unfold Console.high
  refine bind (basic rfl) ?_
  intro w _ _
  apply compute
  unfold Allowed
  apply Tidy.lift
  exact a

theorem raise (g : Console.Arg m i K Γ Bool) (a : SafePage P (r.val x)) :
    Honors h P Q (Console.raise r t s g f₀ δ) x := by
  unfold Console.raise
  refine choose (basic rfl) (decode fun z _ => ?_)
  refine choose (decode fun e u => ?_) (basic rfl)
  apply high
  exact a e u
end Honors

end
end FastLDMI.Saved
