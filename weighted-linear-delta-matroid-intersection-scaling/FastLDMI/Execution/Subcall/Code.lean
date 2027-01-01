import FastLDMI.Execution.Subcall.Prepare
import FastLDMI.Execution.Subcall.Rounds

/-! # A closed instruction set for all eleven kinds of service -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

/-- No constructor for a task, an execution predicate, an elapsed time
or a pair of an arbitrary mathematical function and its cost. Only the
evaluated result of the first expression selects the continuation.
Every leaf or callback is an expression in the time monad. -/
inductive Code : Type → Type → Type 1
  | expr {A B : Type} (f : A → Pulse B) : Code A B
  | decode {A B : Type} (f : A → Pulse (Option B)) : Code A B
  | bind {A B U : Type} (p : Pulse U) (f : U → Code A B) : Code A B
  | growth {A B C : Type} (w : Pages A B C) (R D : ℕ) : Code (A × ℕ) C
  | trials {A U V X I : Type} {n : ℕ} (w : Session A U V X) (d : Data (Fin n) I) : Code A A

/-- Success of the harvest pass carries the requested typed data. A
failed harvest has no continuation here. -/
def accepted (p : A → Pulse (Option B)) : Routine A B :=
  fun x y l => (p x).val = some y ∧ l = eval (p x)

theorem accepted_unique (p : A → Pulse (Option B)) : Unique (accepted p) :=
  fun ⦃_ _ _ _ _⦄ a b => ⟨Option.some.inj (a.1.symm.trans b.1),a.2.trans b.2.symm⟩

def Code.run : {A B : Type} → Code A B → Routine A B
  | _, _, .expr f => direct f
  | _, _, .decode f => accepted f
  | _, _, .bind p k => load p (k p.val).run
  | _, _, .growth w R D => w.run R D
  | _, _, .trials w d => Trial.run w d

theorem Code.unique (f : Code A B) : Unique f.run := by
  induction f with
  | expr e => exact direct_unique e
  | decode e => exact accepted_unique e
  | bind p k ih => exact load_unique p (ih p.val)
  | growth w R D => exact w.single R D
  | trials w d => exact Trial.single w d

/-- Translation to a timing-free program, with cost recovered by
summing the execution instructions. -/
structure Translation (op : Task A B) where
  code : Code A B
  correct : Exact op code.run

namespace Translation

def expr (p : A → Pulse B) : Translation (Platter.procedure p) :=
  ⟨.expr p,direct_exact p⟩

def decode (p : A → Pulse (Option B)) :
    Translation (fun x y t => (p x).val = some y ∧ t = (p x).time) :=
  ⟨.decode p,by
    intro x y t
    change _ ↔ ∃ l, accepted p x y l ∧ t = elapsed l
    simp [accepted,count_eval]⟩

def graph (p : A → Pulse B) : Translation (Gliding.Stations.task p) :=
  ⟨.expr p,by
    intro x y t
    change _ ↔ ∃ l, direct p x y l ∧ t = elapsed l
    rw [← direct_exact p x y t]
    exact and_congr eq_comm eq_comm⟩

def bind (p : Pulse U) {f : U → Task A B} (g : ∀ u, Translation (f u)) :
    Translation (Spiral.start p f) :=
  ⟨.bind p (fun u => (g u).code),load_exact p (g p.val).correct⟩

def growth (w : Pages A B C) (R D : ℕ) :
    Translation (Margin.prepare w.tasks R D) :=
  ⟨.growth w R D,w.exact_run R D⟩

def trials [DecidableEq I] [Field K] [DecidableEq K] {c : Marked.Controller (Fin n) I K}
    {α : I → ℤ} (w : Session (Packet (Fin n) I K) U V X)
    (d : Data (Fin n) I) (e : Exact (Marked.attempt c α) w.run) :
    Translation (Marked.batchOp c α d) :=
  ⟨.trials w d,Trial.exact_run d e⟩

end Translation

end
end FastLDMI.Subcalls
