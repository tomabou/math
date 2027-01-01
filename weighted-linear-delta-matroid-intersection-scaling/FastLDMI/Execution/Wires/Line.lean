import FastLDMI.Execution.Wires.Port

/-! # Wiring and paid instructions for straight-line code

Tuple constructors name existing wires. They do not create or access
arrays. The only zero-event words are identities, product wiring and
a restriction to the domain of a successful decoder. Scalar arithmetic
requires numeric code. The rules have no operation for supplying a
result of an arbitrary function at zero cost. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

inductive Marker
  | load | store | tag | jump | branch

def Marker.event : Marker → Steps.Event
  | .load => .load
  | .store => .store
  | .tag => .tag
  | .jump => .jump
  | .branch => .branch

def mark (e : List Marker) : Script X := basic (e.map Marker.event)

/-- Control words are recorded individually. A local parameter read
and each of the two initial literals use one instruction. -/
inductive Line (k : X → CallTree.Payment) : Type → Type → Type 1 where
  | keep {A : Type} : Line k A A
  | fst {A B : Type} : Line k (A × B) A
  | snd {A B : Type} : Line k (A × B) B
  | domain {A : Type} : Line k (Option A) A
  | one {A : Type} : Line k A ℕ
  | flag {A : Type} : Line k A Bool
  | param {A : Type} (n : ℕ) : Line k A ℕ
  | call {A B : Type} (p : Port k A B) : Line k A B
  | arith {A B : Type} {f : A → B} (p : Machine.Prog f) : Line k A B
  | both {A B C : Type} (p : Line k A B) (q : Line k A C) : Line k A (B × C)
  | seq {A B C : Type} (p : Line k A B) (q : Line k B C) : Line k A C
  | frame {A B : Type} (a : List Marker) (p : Line k A B) (b : List Marker) : Line k A B

namespace Line

def run : {A B : Type} → Line k A B → A → Option (B × Script X)
  | _, _, .keep, x => some (x,[])
  | _, _, .fst, x => some (x.1,[])
  | _, _, .snd, x => some (x.2,[])
  | _, _, .domain, x => x.map fun y => (y,[])
  | _, _, .one, _ => some (1,basic [.literal])
  | _, _, .flag, _ => some (false,basic [.literal])
  | _, _, .param n, _ => some (n,basic [.load])
  | _, _, .call p, x => some (p.issue x)
  | _, _, .arith p, x =>
    let z := Steps.runProg p x
    some (z.value,numeric z)
  | _, _, .both p q, x => do
    let (a,u) ← run p x
    let (b,v) ← run q x
    return ((a,b),u ++ v)
  | _, _, .seq p q, x => do
    let (a,u) ← run p x
    let (b,v) ← run q a
    return (b,u ++ v)
  | _, _, .frame a p b, x => do
    let (y,u) ← run p x
    return (y,mark a ++ u ++ mark b)

def Fires (p : Line k A B) (x : A) (y : B) (l : Script X) : Prop :=
  p.run x = some (y,l)

theorem Fires.single {p : Line k A B} {x : A} {y z : B} {l v : Script X}
    (h : p.Fires x y l) (g : p.Fires x z v) : y = z ∧ l = v :=
  Prod.mk.inj (Option.some.inj (h.symm.trans g))

theorem arith_exact {f : A → B} (p : Machine.Prog f) (x : A) :
    ∃ l : List Steps.Event, (arith (k := k) p).Fires x (f x) (basic l) ∧ l.length = p.time x := by
  obtain ⟨v,c⟩ := Steps.prog_exact p x
  exact ⟨_,by rw [← v]; rfl,c⟩

end Line

end
end FastLDMI.Wires
