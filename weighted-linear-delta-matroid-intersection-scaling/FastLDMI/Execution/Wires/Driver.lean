import FastLDMI.Execution.Wires.Loop

/-! # The three forms of a service body

Besides a straight-line fragment and an initialized loop, a body
may start by evaluating a time-monad expression. Its result selects
the residual code and its operand type. The prefix entry in the
listing is the call to that very expression, followed by one store. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

inductive Driver : {X : Type} → (X → CallTree.Payment) → Type → Type → Type 1
  | line {X A B : Type} {a : X → CallTree.Payment} (p : Line a A B) : Driver a A B
  | loop {X A S H B : Type} {a : X → CallTree.Payment}
      (first : Line a A S) (c : Loop a S H B) : Driver a A B
  | save {U A B : Type} {T : U → Type} {a : ∀ u, T u → CallTree.Payment}
      (p : Pulse U) (f : ∀ u, Driver (a u) A B) :
      Driver (dispatch p (a p.val)) A B

namespace Driver

def Runs : {X A B : Type} → {a : X → CallTree.Payment} →
    Driver a A B → A → B → Script X → Prop
  | _,_,_,_,.line p,x,y,l => p.Fires x y l
  | _,_,_,_,.loop first c,x,y,l =>
      ∃ s u v, first.Fires x s u ∧ c.Runs s y v ∧ l = u ++ v
  | _,_,_,_,.save p f,x,y,l =>
      ∃ v, Runs (f p.val) x y v ∧ l = prepend v

theorem Runs.single {d : Driver k A B} {x : A} {y z : B} {l r : Script X}
    (h : d.Runs x y l) (g : d.Runs x z r) : y = z ∧ l = r := by
  induction d with
  | line p =>
    rw [Runs] at h g
    exact h.single g
  | loop p c =>
    rw [Runs] at h g
    obtain ⟨s,u,v,a,b,rfl⟩ := h
    obtain ⟨_,_,_,a',b',rfl⟩ := g
    obtain ⟨rfl,rfl⟩ := a.single a'
    obtain ⟨rfl,rfl⟩ := b.single b'
    exact ⟨rfl,rfl⟩
  | save p f ih =>
    rw [Runs] at h g
    obtain ⟨v,a,rfl⟩ := h
    obtain ⟨w,b,rfl⟩ := g
    obtain ⟨rfl,rfl⟩ := ih p.val a b
    exact ⟨rfl,rfl⟩
end Driver

end
end FastLDMI.Wires
