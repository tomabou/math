import FastLDMI.Execution.Wires.Compose

/-! # A deterministic loop rule with a charged scalar guard

The test uses the very data obtained by the step. Both branches
append its trace followed by one branch instruction. Only the
continuation actually taken contributes its operands. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

structure Loop (k : X → CallTree.Payment) (S H B : Type) where
  step : Line k S H
  test : Line k (S × H) Bool
  again : Bool
  advance : Line k (S × H) S
  finish : Line k (S × H) B

namespace Loop

def checked (a b : Script X) := a ++ b ++ basic [.branch]

inductive Runs (c : Loop k S H B) : S → B → Script X → Prop where
  | done {s h y a b t}
      (step : c.step.Fires s h a)
      (test : c.test.Fires (s,h) (!c.again) b)
      (out : c.finish.Fires (s,h) y t) : Runs c s y (checked a b ++ t)
  | more {s h z y a b u t}
      (step : c.step.Fires s h a)
      (test : c.test.Fires (s,h) c.again b)
      (next : c.advance.Fires (s,h) z u)
      (tail : Runs c z y t) : Runs c s y (checked a b ++ u ++ t)

theorem Runs.single {c : Loop k S H B} {s : S} {x y : B} {l r : Script X}
    (h : c.Runs s x l) (g : c.Runs s y r) : x = y ∧ l = r := by
  induction h generalizing y r with
  | done a b f =>
    cases g with
    | done a' b' f' =>
      obtain ⟨rfl,rfl⟩ := a.single a'
      obtain ⟨_,rfl⟩ := b.single b'
      obtain ⟨rfl,rfl⟩ := f.single f'
      exact ⟨rfl,rfl⟩
    | more a' b' _ _ =>
      obtain ⟨rfl,_⟩ := a.single a'
      have e := (b.single b').1
      cases d : c.again <;> rw [d] at e <;> cases e
  | more a b u _ ih =>
    cases g with
    | done a' b' _ =>
      obtain ⟨rfl,_⟩ := a.single a'
      have e := (b.single b').1
      cases d : c.again <;> rw [d] at e <;> cases e
    | more a' b' u' tail =>
      obtain ⟨rfl,rfl⟩ := a.single a'
      obtain ⟨_,rfl⟩ := b.single b'
      obtain ⟨rfl,rfl⟩ := u.single u'
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

end Loop

end
end FastLDMI.Wires
