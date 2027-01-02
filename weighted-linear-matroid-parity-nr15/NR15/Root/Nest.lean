import NR15.Root.ForJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Nest
open NR53 NR15.Run Finset NR15.Root.Index

variable {F X Y : Type} [Field F] [DecidableEq F]

/-- Dynamic recursion through a single uniform machine and a stack of suspended calls. -/
structure Processor (F X Y : Type) [Field F] [DecidableEq F] where
  done : X → Bool
  fd : Fixed F done
  recurse : X → Bool
  fr : Fixed F recurse
  direct : Job F X X
  fork : Job F X (X × X)
  answer : Job F X Y
  pop : Job F (X × Y) X

inductive Work (P : Processor F X Y) : X → Y → ℕ → Prop where
  | halt {x : X} {y : Y} {n : ℕ} (d : P.done x = true) (a : P.answer.Runs x y n) :
    Work P x y n
  | next {x x' : X} {y : Y} {m n : ℕ} (d : P.done x = false) (r : P.recurse x = false)
      (b : P.direct.Runs x x' m) (a : Work P x' y n) : Work P x y (m+n)
  | node {x x' w z : X} {y y' : Y} {m n p t : ℕ}
      (d : P.done x = false) (r : P.recurse x = true)
      (b : P.fork.Runs x (z,w) m) (u : Work P w y n)
      (e : P.pop.Runs (z,y) x' p) (a : Work P x' y' t) : Work P x y' (m+n+p+t)
  | inc {x : X} {y : Y} {n m : ℕ} (a : Work P x y n) (g : n ≤ m) : Work P x y m

abbrev State (X : Type) := X × ℕ × Mem X

namespace Processor
variable (P : Processor F X Y)

def test (r : State X) : Bool := decide (0 < r.2.1) || !(P.done r.1)

def resume : Job F (State X) (State X) :=
  (P.answer.along (fun r => r.1) (by circuit)).seq <|
    (P.pop.along (fun r => (r.1.2.2 (r.1.2.1-1),r.2)) (by circuit)).seq <|
      Job.step (fun r => (r.2,r.1.1.2.1-1,r.1.1.2.2)) (by circuit)

def push : Job F (State X) (State X) :=
  (P.fork.along (fun r => r.1) (by circuit)).seq <|
    Job.step (fun r => (r.2.2,r.1.2.1+1,store r.1.2.2 r.1.2.1 r.2.1)) (by circuit)

def advance : Job F (State X) (State X) :=
  (P.direct.along (fun r => r.1) (by circuit)).seq <|
    Job.step (fun r => (r.2,r.1.2)) (by circuit)

def machine : Job F (State X) (State X) :=
  Job.toggle (fun x => P.done x.1) (Fixed.var.fst.seq P.fd) P.resume
    (Job.toggle (fun x => P.recurse x.1) (Fixed.var.fst.seq P.fr) P.push P.advance)

def execute : Job F (X × ℕ) Y :=
  (Job.step (fun r => ((r.1,0,fun _ => r.1),r.2)) (by circuit)).seq <|
    (P.machine.loop P.test (either ((Fixed.num 0).lt Fixed.var.snd.fst) (NR15.Run.inv (Fixed.var.fst.seq P.fd)))).seq <|
      (Job.step (fun x => x.1) (by circuit)).seq P.answer
end Processor

end NR15.Root.Nest
