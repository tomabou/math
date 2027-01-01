import FastLDMI.Execution.Recording.Line

/-! # Every instruction is distinguished by its finite scalar data -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

instance (z : Listing.Label i) : Layout K (Saved.Input m i K n z) := by
  cases z <;> simp only [Saved.Input,Roster.Operand] <;> infer_instance

abbrev Method (m i : ℕ) (K : Type) (n : ℕ) :=
  Σ z, Saved.Input m i K n z

abbrev Alphabet (m i : ℕ) (K : Type) (n : ℕ) :=
  CallTree.Simple ⊕ Saved.Line m i K n ⊕ Steps.Event ⊕ Method m i K n

def args : Saved.Instruction m i K n → Alphabet m i K n
  | .outer x => .inl x
  | .line x => .inr (.inl x)
  | .control x => .inr (.inr (.inl x))
  | .service z d => .inr (.inr (.inr ⟨z,d⟩))

def form : Alphabet m i K n → Saved.Instruction m i K n
  | .inl x => .outer x
  | .inr (.inl x) => .line x
  | .inr (.inr (.inl x)) => .control x
  | .inr (.inr (.inr ⟨z,d⟩)) => .service z d

instance : Layout K (Saved.Instruction m i K n) :=
  retype K args (by
    have h : Function.LeftInverse (form (m:=m) (i:=i) (K:=K) (n:=n)) args := by
      intro x; cases x <;> rfl
    exact h.injective)

theorem lossless {u v : Saved.Instruction m i K n} :
    record K u = record K v ↔ u = v := record_eq

end
end FastLDMI.Recording
