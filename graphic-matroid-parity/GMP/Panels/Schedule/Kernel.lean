import GMP.Panels.Boot
import GMP.Shell.Close

/-!
# The paid scan and terminal decoder

The numerical service owns its arrays. At the end of the scan it is
discarded. A single backward tape sweep applies the final choice of each
maximal shell to the mask that already contains the direct changes.
-/

namespace GMP.Panels.Kernel

open GMP.Cost Commit Stack

abbrev Ending := ℕ × Array GMP.Shell.Position × Array GMP.Shell.Gate
abbrev Assets := (ℕ × ℕ) × Mask × Array GMP.Shell.Position × Array GMP.Shell.Gate
abbrev Supply (S : Type) := (S × Assets) × Commit.Draft
abbrev Active (S : Type) := (S × Assets) × Commit.Installed
abbrev Last (S : Type) := Ending × Stack.Result (Aux × S)
abbrev Answer := Mask × Bool

variable {S : Type} (p : Trial (Aux × S))

def sweep (z : Active S) : Run (Last S) :=
  let r := z.1.2
  let v := z.2
  let keep : Ending := (r.1.2,r.2.2)
  let call : Stack.Input (Aux × S) :=
    ((r.1,v.2.2),((v.1.1,z.1.1),v.1.2),v.2.1,r.2.1)
  frame (Stack.pass p).run (keep,call)

abbrev Decoder := GMP.Shell.Close.Input → Run Mask

def finishWith (q : Decoder) (z : Last S) : Run Answer :=
  Cost.bind (Cost.eq z.2.2 z.1.1) fun full =>
  let log : Log := z.2.1.1.1.1.1.1.1
  let out := frame q (full,
    (z.1.2.1,log.1.2),z.1.2.2,z.2.1.2.2)
  ((out.1.2,out.1.1),out.2)

abbrev finish := finishWith (S := S) GMP.Shell.Close.run

def run (z : Supply S) : Run Answer :=
  Cost.bind (frame Commit.boot z) fun input =>
  Cost.bind (sweep p input) finish

theorem sweep_checked : Checked Bit (sweep p) := by
  have mv : Move Bit (fun z : Active S =>
      let r := z.1.2
      let v := z.2
      (((r.1.2,r.2.2) : Ending),
        (((r.1,v.2.2),((v.1.1,z.1.1),v.1.2),v.2.1,r.2.1) : Stack.Input (Aux × S)))) := by
    certify_cost
  have checked := Checked.input mv (Checked.frame (W := Ending) (Stack.pass p).checked)
  exact checked

theorem finishWith_checked {q : Decoder} (ready : Checked Bit q) :
    Checked Bit (finishWith (S := S) q) := by
  have mv : Move Bit (fun y : Last S × Bool =>
      let z := y.1
      let log : Log := z.2.1.1.1.1.1.1.1
      (y.2,((z.1.2.1,log.1.2),z.1.2.2,z.2.1.2.2))) := by
    certify_cost
  have run : Checked Bit (fun y : Last S × Bool =>
      let z := y.1
      let log : Log := z.2.1.1.1.1.1.1.1
      let out := frame q (y.2,(z.1.2.1,log.1.2),z.1.2.2,z.2.1.2.2)
      ((out.1.2,out.1.1),out.2)) :=
    .output (.input mv (.frame ready)) Move.swap
  have check : Expr Bit (fun z : Last S => Cost.eq z.2.2 z.1.1) := by certify_cost
  exact .bind check run

theorem finish_checked : Checked Bit (finish (S := S)) :=
  finishWith_checked GMP.Shell.Close.checkedRun

theorem checked : Checked Bit (run p) :=
  .pipe (.frame boot_checked) (.pipe (sweep_checked p) finish_checked)

end GMP.Panels.Kernel
