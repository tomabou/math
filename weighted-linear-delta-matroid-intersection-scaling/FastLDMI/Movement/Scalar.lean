import FastLDMI.Execution.Steps.Events
import FastLDMI.ScalingMark

/-! # A finite scalar language for testing limits and setting trial distances -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false


/-- A path selects a single slot of a fixed tuple of local variables.
The path is part of the code. The tuple stores scalar values or handles. -/
inductive Slot : Type → Type → Type 1
  | here {A : Type} : Slot A A
  | left {A B C : Type} : Slot A C → Slot (A × B) C
  | right {A B C : Type} : Slot B C → Slot (A × B) C

def Slot.get : {A B : Type} → Slot A B → A → B
  | _,_,.here,x => x
  | _,_,.left p,x => p.get x.1
  | _,_,.right p,x => p.get x.2

/-- Expressions have no function literals, cost fields, arbitrary maps,
or comparison of arrays. Accesses to array cells expose both the handle
and the single index. -/
inductive Code : Type → Type → Type 1
  | var {A B : Type} : Slot A B → Code A B
  | zero {A : Type} : Code A ℕ
  | one {A : Type} : Code A ℕ
  | two {A : Type} : Code A ℤ
  | four {A : Type} : Code A ℤ
  | nil {A : Type} : Code A (Option ℕ)
  | read {A B V : Type} : Code A (V → B) → Code A V → Code A B
  | bit {A V : Type} [DecidableEq V] : Code A (Finset V) → Code A V → Code A Bool
  | mark {A : Type} : Code A Scaling.Mark → Code A ℤ
  | add {A : Type} : Code A ℕ → Code A ℕ → Code A ℕ
  | sub {A : Type} : Code A ℤ → Code A ℤ → Code A ℤ
  | mul {A : Type} : Code A ℤ → Code A ℤ → Code A ℤ
  | signed {A : Type} : Code A ℕ → Code A ℤ
  | half {A : Type} : Code A ℤ → Code A ℤ
  | positive {A : Type} : Code A ℤ → Code A ℕ
  | magnitude {A : Type} : Code A ℤ → Code A ℕ
  | less {A : Type} : Code A ℕ → Code A ℕ → Code A Bool
  | le {A : Type} : Code A ℕ → Code A ℕ → Code A Bool
  | some {A : Type} : Code A ℕ → Code A (Option ℕ)
  | test {A B : Type} : Code A Bool → Code A B → Code A B → Code A B
  | cases {A B : Type} : Code A (Option ℕ) → Code A B → Code (ℕ × A) B → Code A B
  | save {A B : Type} : Code A B → Code A B

/-- The interpreter is the only source of the word-level events. -/
def run : {A B : Type} → Code A B → A → Evaluation B
  | _,_,.var p,x => ⟨p.get x,[.load]⟩
  | _,_,.zero,_ => ⟨0,[.literal]⟩
  | _,_,.one,_ => ⟨1,[.literal]⟩
  | _,_,.two,_ => ⟨2,[.literal]⟩
  | _,_,.four,_ => ⟨4,[.literal]⟩
  | _,_,.nil,_ => ⟨none,[.literal]⟩
  | _,_,.read a i,x =>
    let y := run a x
    let j := run i x
    ⟨y.value j.value,y.events ++ j.events ++ [.fetch]⟩
  | _,_,@Code.bit _ _ _eq a i,x =>
    let y := run a x
    let j := run i x
    ⟨decide (j.value ∈ y.value),y.events ++ j.events ++ [.fetch]⟩
  | _,_,.mark a,x =>
    let y := run a x
    ⟨y.value.z,y.events ++ [.load]⟩
  | _,_,.add a b,x =>
    let y := run a x
    let z := run b x
    ⟨y.value + z.value,y.events ++ z.events ++ [.arithmetic]⟩
  | _,_,.sub a b,x =>
    let y := run a x
    let z := run b x
    ⟨y.value - z.value,y.events ++ z.events ++ [.arithmetic]⟩
  | _,_,.mul a b,x =>
    let y := run a x
    let z := run b x
    ⟨y.value * z.value,y.events ++ z.events ++ [.arithmetic]⟩
  | _,_,.signed a,x =>
    let y := run a x
    ⟨(y.value : ℤ),y.events ++ [.arithmetic]⟩
  | _,_,.half a,x =>
    let y := run a x
    ⟨y.value / 2,y.events ++ [.literal,.divide]⟩
  | _,_,.positive a,x =>
    let y := run a x
    ⟨y.value.toNat,y.events ++ [.literal,.compare,.branch,.index]⟩
  | _,_,.magnitude a,x =>
    let y := run a x
    ⟨y.value.natAbs,y.events ++ [.literal,.compare,.branch,.arithmetic]⟩
  | _,_,.less a b,x =>
    let y := run a x
    let z := run b x
    ⟨decide (y.value < z.value),y.events ++ z.events ++ [.compare]⟩
  | _,_,.le a b,x =>
    let y := run a x
    let z := run b x
    ⟨decide (y.value ≤ z.value),y.events ++ z.events ++ [.compare]⟩
  | _,_,.some a,x =>
    let y := run a x
    ⟨Option.some y.value,y.events ++ [.store,.store]⟩
  | _,_,.test p a b,x =>
    (run p x).cond (fun _ => run a x) (fun _ => run b x)
  | _,_,.cases a b c,x =>
    (run a x).option (fun _ => run b x) (fun n => run c (n,x))
  | _,_,.save a,x =>
    let y := run a x
    ⟨y.value,y.events ++ [.store]⟩

end
end FastLDMI.Movement
