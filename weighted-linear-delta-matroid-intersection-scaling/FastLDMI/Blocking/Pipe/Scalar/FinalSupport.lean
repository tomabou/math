import FastLDMI.Blocking.Pipe.Scalar.OutwardPaid

/-! The entire physical support reconstruction, allowing a delayed row handle on all candidate probes. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

theorem recover_cost (o : Arms.Dag.Order I) (δ : ℕ) (t : Guide A S L)
    (p : Palette A S L φ) (e : Pipe.Fits A S L aPlan) :
    (recover o δ A (L \ S) φ aPlan).cost ≤
      2000*(o.axis.len+1)*(words aPlan + δ + 1) := by
  obtain ⟨u,_,c⟩ := Pipe.finish_valid t p e
  have h := inward_cost o (L \ S) φ aPlan
  have r := outward_cost o δ u.partition e c (M:=∅) (by simp [Sealed])
  have z := invoke_time (clearCode K o.axis) ()
  simp only [recover,inward_value,invoke_value]
  simp only [card_empty,Nat.zero_mul,Nat.add_zero,←o.axis.length_eq] at r
  have a : 600*(o.axis.len+1)*words aPlan +
      (1000*(o.axis.len+1)*words aPlan + o.axis.len*(25*(δ+1))) +
      100*(o.axis.len+1) ≤ 2000*(o.axis.len+1)*(words aPlan + δ + 1) := by
    nlinarith
  scalar_charges

def debt (p : Reply I K) :=
  match p with
  | .win q => words q
  | .loss _ => 0

def due : Option (Plan I K) → ℕ
  | none => 0
  | some p => words p

def mass (rs : List (Reply I K)) := (rs.map debt).sum

@[simp] theorem mass_empty : mass (I:=I) (K:=K) [] = 0 := rfl

@[simp] theorem mass_cons (r : Reply I K) (rs : List (Reply I K)) :
    mass (r::rs) = debt r + mass rs := by simp [mass]

@[simp] theorem mass_append (rs ss : List (Reply I K)) :
    mass (rs ++ ss) = mass rs + mass ss := by simp [mass]

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
