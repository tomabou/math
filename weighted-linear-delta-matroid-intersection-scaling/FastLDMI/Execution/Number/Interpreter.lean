import FastLDMI.Execution.Number.Tree

/-! Evaluate numerical code by recursion on its instructions. A continuation consumes the result from its child. The bound index and the denotation have no operational role. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

def runNumber {A B : Type} {n : ℕ} {f : A → B} (p : Code n f) (x : A) : Evaluation B :=
  match p with
  | .atom a => numberAtom a x
  | .pair a b => paired (runNumber a x) (runNumber b x)
  | .seq a b => compose (runNumber a x) (fun y => runNumber b y)
  | .bind a b => keep x (runNumber a x) (fun y => runNumber b y)
  | .branch t a b =>
    Evaluation.cond (runNumber t x) (fun _ => runNumber a x) (fun _ => runNumber b x)
  | .option t a b =>
    option (runNumber t x) (fun _ => runNumber a x) (fun y => runNumber b (x,y))
  | .table _ a => numberTable (fun i => runNumber a (x,i))
  | .mask _ a => numberMask (fun i => runNumber a (x,i))
  | .forward _ a b =>
    numberForward (runNumber a x) (fun y i => runNumber b ((x,i),y))
  | .backward _ a b =>
    numberBackward (runNumber a x) (fun i y => runNumber b ((x,i),y))
  | .tree a b c d e f g h =>
    numberTree (runNumber a x) (runNumber b x) (runNumber c x) (runNumber d x)
      (runNumber e x) (runNumber f x) (runNumber g x) (runNumber h x)

def runProg {f : A → B} (p : Prog f) (x : A) := runNumber p.code x

end FastLDMI.Steps
