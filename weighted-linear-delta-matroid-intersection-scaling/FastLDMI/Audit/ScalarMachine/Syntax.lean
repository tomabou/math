import FastLDMI.Audit.ScalarMachine.Atom

/-!
# Program erasure

Only typed operations and loop extents occur in a program. An equality
transport used in a specification leaves exactly the same instructions.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

inductive Instruction : Type → Type → Type 1 where
  | atom {A B} : Primitive A B → Instruction A B
  | pair {A B C} : Instruction A B → Instruction A C → Instruction A (B × C)
  | seq {A B C} : Instruction A B → Instruction B C → Instruction A C
  | bind {A B C} : Instruction A B → Instruction (A × B) C → Instruction A C
  | branch {A B} : Instruction A Bool → Instruction A B → Instruction A B → Instruction A B
  | option {A B C} :
      Instruction A (Option C) → Instruction A B → Instruction (A × C) B → Instruction A B
  | table {A B} (m : ℕ) : Instruction (A × Fin m) B → Instruction A (Fin m → B)
  | mask {A} (m : ℕ) : Instruction (A × Fin m) Bool → Instruction A (Mask m)
  | forward {A B} (m : ℕ) :
      Instruction A B → Instruction ((A × Fin m) × B) B → Instruction A B
  | backward {A B} (m : ℕ) :
      Instruction A B → Instruction ((A × Fin m) × B) B → Instruction A B
  | tree {A t m} :
      Instruction A (Mask m) → Instruction A (Mask m) →
      Instruction A (Fin m → Fin m) → Instruction A (Fin m → Fin m) →
      Instruction A (Fin m → Bool) → Instruction A (Fin m → Fin m → Bool) →
      Instruction A (Fin t → Fin m) → Instruction A (Fin m → ℕ) →
      Instruction A (HeapTree t m)

def erase {A B : Type} {k : ℕ} {f : A → B} (p : Code k f) : Instruction A B :=
  match p with
  | .atom a => .atom (eraseAtom a)
  | .pair a b => .pair (erase a) (erase b)
  | .seq a b => .seq (erase a) (erase b)
  | .bind a b => .bind (erase a) (erase b)
  | .branch t a b => .branch (erase t) (erase a) (erase b)
  | .option t a b => .option (erase t) (erase a) (erase b)
  | .table m a => .table m (erase a)
  | .mask m a => .mask m (erase a)
  | .forward m a b => .forward m (erase a) (erase b)
  | .backward m a b => .backward m (erase a) (erase b)
  | .tree v w l r s u p n => .tree (erase v) (erase w) (erase l) (erase r)
      (erase s) (erase u) (erase p) (erase n)

def compile {A B : Type} {f : A → B} (p : Prog f) : Instruction A B := erase p.code

variable {A B : Type} {f g : A → B} {k : ℕ}

theorem erase_asFunction (p : Code k f) (e : ∀ x, f x = g x) :
    erase (p.asFunction e) = erase p := by
  have h : f = g := funext e
  subst g
  rfl

theorem compile_cast (p : Prog f) (e : ∀ x, f x = g x) :
    compile (p.cast e) = compile p := erase_asFunction p.code e

end FastLDMI.Audit.ScalarMachine
