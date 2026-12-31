import NR53.TieLabDigitProjection

/-! Keep the marked paid carry at each valid digit index. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable (t : Phase.Trial F) (ed : Edition F δ)

def carry (i : Active F) : (j : ℕ) →
    {a : Carry F // j ≤ count i → Phase.Invariant (frame i j) a ∧ Recorded (frame i j) a}
  | 0 => ⟨Phase.seed (frame i 0),fun _ => ⟨seed_ok i,recorded_seed i⟩⟩
  | j+1 =>
    let a := carry i j
    if h : j < count i then
      let v : Phase.Trial F := ⟨⟨i,⟨j,h⟩⟩,a.val,(a.property h.le).1,(a.property h.le).2⟩
      ⟨next v ed,fun _ => recorded v ed⟩
    else ⟨a.val,fun l => False.elim (h l)⟩

def current (i : Active F) (j : ℕ) := (carry ed i j).val
def answer (i : Active F) := (current ed i (count i)).1

theorem holds (i : Active F) (j : ℕ) (h : j ≤ count i) :
    Phase.Invariant (frame i j) (current ed i j) ∧ Recorded (frame i j) (current ed i j) :=
  (carry ed i j).property h

end NR53.Branched.Rescan.Outer
