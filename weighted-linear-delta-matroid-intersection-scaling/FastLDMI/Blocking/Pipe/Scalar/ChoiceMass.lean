import FastLDMI.Blocking.Pipe.Scalar.PathMass

/-! The memo, branch and masking transitions preserve the answer size or attach one path reservation and one pivot. -/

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

theorem flat_mass (L : Finset I) (ord : I → X) (p : FlatLog I X K) (m : Memo X I K) :
    due (p.eval L ord m).2 ≤ mass p.answers + 2*p.strokes.length := by
  cases p with
  | stop => simp [FlatLog.eval,due]
  | lift a b e x z d =>
    simp only [FlatLog.eval,FlatLog.answers,FlatLog.strokes,List.length_cons,
      PathLog.submit,attach_due]
    have h := path_mass L ord d (FlatLog.loaded m b e x z)
    omega

@[simp] theorem attach_debt (a b : X) (u : Choice I X K) :
    debt (Choice.attach a b u).2 = debt u.2 := by
  unfold Choice.attach
  split <;> rfl

@[simp] theorem seal_debt (T : Finset I) (ψ : I → I) (a b : X) (s : Sides I)
    (v : Choice I X K) : debt (Choice.seal T ψ a b s v).2 = debt v.2 := by
  rw [Choice.seal,attach_debt]
  cases v with
  | mk _ r => cases r <;> rfl

@[simp] theorem path_debt (b : X) (u : PathLog.Outcome I X K) :
    debt (Choice.path b u).2 = due u.2 := by
  cases u with
  | mk _ p => cases p <;> rfl

@[simp] theorem flat_debt (b : X) (s : Sides I) (w : Option (X × (I → K)))
    (u : PathLog.Outcome I X K) : debt (Choice.flat b s w u).2 = due u.2 := by
  cases u with
  | mk _ p => cases p <;> cases w <;> rfl

theorem lift_debt (f : ForkData I X K) (A : I → I → K) (T L : Finset I)
    (ψ : I → I) (v : Choice I X K) :
    debt (f.lift A T L ψ v).2 ≤ debt v.2 + 2 := by
  cases v with
  | mk m r => cases r <;> simp [ForkData.lift,debt,words] <;> omega

theorem unwind_debt (f : ForkData I X K) (L : Finset I) (s : Sides I)
    (W : Finset I) (v : Choice I X K) :
    debt (f.unwind L s W v).2 ≤ debt v.2 + 1 := by
  unfold ForkData.unwind
  cases f.loan <;> simp only [attach_debt] <;> cases f.kind <;>
    cases v.2 <;> simp [revise,debt,words,unmask] <;> omega

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
