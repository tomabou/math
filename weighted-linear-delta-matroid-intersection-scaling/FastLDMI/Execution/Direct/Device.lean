import FastLDMI.Execution.Direct.Iteration
import FastLDMI.Execution.Wires.Cost

/-! # Devices for the whole table, with scalar control implemented by instruction trees -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires.Direct
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

inductive Device : {X : Type} → (X → CallTree.Payment) → Type → Type → Type 1
  | line {X A B : Type} {a : X → CallTree.Payment} (p : Net a A B) : Device a A B
  | loop {X A S H B : Type} {a : X → CallTree.Payment}
      (first : Net a A S) (c : Cycle a S H B) : Device a A B
  | save {U A B : Type} {T : U → Type} {a : ∀ u, T u → CallTree.Payment}
      (p : Pulse U) (f : ∀ u, Device (a u) A B) :
      Device (dispatch p (a p.val)) A B

namespace Device

def Runs : {X A B : Type} → {a : X → CallTree.Payment} →
    Device a A B → A → B → Script X → Prop
  | _,_,_,_,.line p,x,y,l => p.Runs x y l
  | _,_,_,_,.loop first c,x,y,l =>
      ∃ s u v, first.Runs x s u ∧ c.Runs s y v ∧ l = u ++ v
  | _,_,_,_,.save p f,x,y,l =>
      ∃ v, Runs (f p.val) x y v ∧ l = prepend v

end Device

def lowerDriver : {X A B : Type} → {a : X → CallTree.Payment} →
    Driver a A B → Device a A B
  | _,_,_,_,.line p => .line (erase p)
  | _,_,_,_,.loop first c => .loop (erase first) (strip c)
  | _,_,_,_,@Driver.save U A B T a p f =>
    .save (T := T) (a := a) p (fun u => lowerDriver (f u))

theorem exact_device {d : Driver k A B} {x : A} {y : B} {l : Script X} :
    (lowerDriver d).Runs x y l ↔ d.Runs x y l := by
  induction d with
  | line p => exact exact_line p x y l
  | loop p c =>
    simp only [lowerDriver,Device.Runs,Driver.Runs,exact_cycle,exact_line]
  | save p f ih =>
    rw [lowerDriver,Device.Runs,Driver.Runs]
    exact exists_congr fun _ => and_congr (ih p.val) Iff.rfl

theorem service_exact {op : Scaling.Task A B} (s : Translation op) (x : A) (y : B) (t : ℕ) :
    op x y t ↔ ∃ l, (lowerDriver (build s.code)).Runs x y l ∧
      t = cost (compile s.code).act l := by
  simp only [exact_device]
  exact exact_cost s x y t

end
end FastLDMI.Wires.Direct
