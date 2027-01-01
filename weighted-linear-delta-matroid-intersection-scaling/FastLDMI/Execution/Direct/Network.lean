import FastLDMI.Execution.Wires.Compose
import FastLDMI.Audit.ScalarMachine.Correct

/-! # An execution rule containing only the numerical syntax

In a net the arithmetic port holds an instruction tree. Its type carries
neither a function specification nor a time bound. Its input, output and
primitive events must come from the same scalar-machine derivation. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires.Direct
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

inductive Net (k : X → CallTree.Payment) : Type → Type → Type 1 where
  | keep {A : Type} : Net k A A
  | fst {A B : Type} : Net k (A × B) A
  | snd {A B : Type} : Net k (A × B) B
  | domain {A : Type} : Net k (Option A) A
  | one {A : Type} : Net k A ℕ
  | flag {A : Type} : Net k A Bool
  | param {A : Type} (n : ℕ) : Net k A ℕ
  | call {A B : Type} (p : Port k A B) : Net k A B
  | arith {A B : Type} (p : Audit.ScalarMachine.Instruction A B) : Net k A B
  | both {A B C : Type} (p : Net k A B) (q : Net k A C) : Net k A (B × C)
  | seq {A B C : Type} (p : Net k A B) (q : Net k B C) : Net k A C
  | frame {A B : Type} (a : List Marker) (p : Net k A B) (b : List Marker) : Net k A B

namespace Net

def Runs : {A B : Type} → Net k A B → A → B → Script X → Prop
  | _,_,.keep,x,y,l => y = x ∧ l = []
  | _,_,.fst,x,y,l => y = x.1 ∧ l = []
  | _,_,.snd,x,y,l => y = x.2 ∧ l = []
  | _,_,.domain,x,y,l => x = some y ∧ l = []
  | _,_,.one,_,y,l => y = 1 ∧ l = basic [.literal]
  | _,_,.flag,_,y,l => y = false ∧ l = basic [.literal]
  | _,_,.param n,_,y,l => y = n ∧ l = basic [.load]
  | _,_,.call p,x,y,l => y = (p.issue x).1 ∧ l = input (p.key x)
  | _,_,.arith p,x,y,l =>
      ∃ r, Audit.ScalarMachine.runs p x r ∧ y = r.value ∧ l = basic r.events
  | _,_,.both p q,x,y,l =>
      ∃ u v, Runs p x y.1 u ∧ Runs q x y.2 v ∧ l = u ++ v
  | _,_,.seq p q,x,y,l =>
      ∃ w u v, Runs p x w u ∧ Runs q w y v ∧ l = u ++ v
  | _,_,.frame a p b,x,y,l =>
      ∃ u, Runs p x y u ∧ l = mark a ++ u ++ mark b
end Net

def erase : {A B : Type} → Line k A B → Net k A B
  | _,_,.keep => .keep
  | _,_,.fst => .fst
  | _,_,.snd => .snd
  | _,_,.domain => .domain
  | _,_,.one => .one
  | _,_,.flag => .flag
  | _,_,.param n => .param n
  | _,_,.call p => .call p
  | _,_,.arith p => .arith (Audit.ScalarMachine.compile p)
  | _,_,.both p q => .both (erase p) (erase q)
  | _,_,.seq p q => .seq (erase p) (erase q)
  | _,_,.frame a p b => .frame a (erase p) b

end
end FastLDMI.Wires.Direct
