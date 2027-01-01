import FastLDMI.Movement.Scalar
import FastLDMI.Window.Ruler.Scale

/-! # The two inputs to the absolute-value sums -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]

/-- Compare a completed event-generating computation with the old
procedure on the very same data. No upper bound on a different input
is part of the comparison. -/
def Fits (p : Evaluation A) (q : MM.Result A) : Prop :=
  p.value = q.value ∧ p.events.length ≤ q.cost

def amount : Code (((I → ℤ) × (I → Scaling.Mark)) × I) ℤ :=
  let i : Code (((I → ℤ) × (I → Scaling.Mark)) × I) I := Code.var (.right .here)
  .save (.mul .four (.sub (.read (.var (.left (.left .here))) i)
    (.mark (.read (.var (.left (.right .here))) i))))

def endpoint : Code ((T → ℤ) × T) ℤ :=
  .save (.read (.var (.left .here)) (.var (.right .here)))

def addAbs : Code (ℤ × ℕ) ℕ :=
  .save (.add (.magnitude (.var (.left .here))) (.var (.right .here)))

def plusOne : Code (ℕ × ℕ) ℕ :=
  .save (.add (.add (.var (.left .here)) (.var (.right .here))) .one)

theorem amount_run (a : I → ℤ) (p : I → Scaling.Mark) (i : I) :
    (run amount ((a,p),i)).Emits (4 * (a i - (p i).z)) 11 := ⟨rfl,rfl⟩

theorem amount_fits (a : I → ℤ) (p : I → Scaling.Mark) (i : I) :
    Fits (run amount ((a,p),i)) (Ruler.digit a p i) :=
  ⟨rfl,show 11 ≤ 12 by decide⟩

theorem endpoint_run (d : T → ℤ) (t : T) :
    (run endpoint (d,t)).Emits (d t) 4 := ⟨rfl,rfl⟩

theorem endpoint_fits (d : T → ℤ) (t : T) :
    Fits (run endpoint (d,t)) (Ruler.fee d t) := ⟨rfl,le_rfl⟩

theorem addAbs_run (a : ℤ) (b : ℕ) :
    (run addAbs (a,b)).Emits (a.natAbs+b) 8 := ⟨rfl,rfl⟩

theorem plusOne_run (a b : ℕ) :
    (run plusOne (a,b)).Emits (a+b+1) 6 := ⟨rfl,rfl⟩

end
end FastLDMI.Movement
