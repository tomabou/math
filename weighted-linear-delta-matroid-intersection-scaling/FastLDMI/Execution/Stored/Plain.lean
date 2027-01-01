import FastLDMI.Execution.Stored.Tidy

/-! # Recognizing local programs without cache updates -/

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

def noUpdate : {A : Type} → Locals.Invoke m i K Γ A → Bool
  | _,.update .. => false
  | _,_ => true

def plain : {Γ A : Type} → Locals.Plan m i K Γ A → Bool
  | _,_,.read _ | _,_,.seal _ => true
  | _,_,.invoke v => noUpdate v
  | _,_,.bind f g | _,_,.choose _ f g | _,_,.view _ f g => plain f && plain g
  | _,_,.left a | _,_,.right a | _,_,.selectLeft a | _,_,.selectRight a
  | _,_,.selectBoth a => plain a

theorem Tidy.bind {r : Locals.Plan m i K Γ A} {s : Locals.Plan m i K (Γ × A) B}
    {x : Γ} (a : Tidy P (r.eval p x).tape)
    (d : Tidy P (s.eval p (x,(r.eval p x).value)).tape) :
    Tidy P ((Locals.Plan.bind r s).eval p x).tape :=
  a.append (.unit _ d)

theorem Tidy.method {r : Locals.Invoke m i K Γ A} {x : Γ} (d : noUpdate r = true) :
    Tidy P (r.run p x).tape := by
  intro w e
  rw [List.mem_singleton.mp (show w ∈ [Boundary.Line.method (r.target p x)] from e)]
  cases r <;> first | exact True.intro | cases d

theorem Tidy.basic (r : Locals.Plan m i K Γ A) (x : Γ) (h : plain r = true) :
    Tidy P (r.eval p x).tape := by
  induction r with
  | read => exact read _ _
  | «seal» => exact «seal» _ _
  | invoke => exact method h
  | bind f g u v =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    exact bind (u x a) (v _ c)
  | choose d f g u v =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    rw [Locals.Plan.eval,Script.choose]
    split
    · exact unit _ (unit _ (u x a))
    exact unit _ (unit _ (v x c))
  | view d f g u v =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    rw [Locals.Plan.eval,Script.view]
    cases d.val p x with
    | inl j => exact unit _ (unit _ (unit _ (u (x,j) a)))
    | inr j => exact unit _ (unit _ (unit _ (v (x,j) c)))
  | left f u | right f u | selectLeft f u | selectRight f u | selectBoth f u =>
    rw [Locals.Plan.eval]
    exact rows _ _ (fun j => u (x,j) h)

end
end FastLDMI.Saved
