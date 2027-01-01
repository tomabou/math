import FastLDMI.Blocking.Pipe.Scalar.WinnerMass

/-! Construct the selected support after the forward run has determined the final colors. -/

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

variable {D : Type} {link : Memo.Link X I K} {out : Ending D link} {hit : Hit D I K}

def action (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K) (T : Finset I)
    (r : Resolution D I K) : Result (Option (Bid D I K × Finset I)) :=
  match r.selected with
  | none => ⟨none,fetch1+test1+produce 1⟩
  | some (q,p) =>
    let x := recover o δ A T r.colors p
    ⟨some (q,x.value),readNode 3+fetch1+callWith 6+x.cost+produce 3⟩

def ExactResult (A : I → I → K) (S L : Finset I) (out : Ending D link)
    (q : Option (Bid D I K × Finset I)) :=
  (out.winner = none ∧ q = none) ∨
  ∃ h P n, Award A S L out h P n ∧ q = some (h.request,P)

theorem action_correct (δ : ℕ) (sorted : SortedRows o) (g : Guide A S L)
    (v : VerifiedPeriod A S L φ out) :
    ExactResult A S L out (action o δ A (L \ S) (reportEnding out)).value := by
  cases p : out.winner with
  | none => exact .inl ⟨p,by simp [action,reportEnding,p]⟩
  | some h =>
    obtain ⟨P,n,t⟩ := v.award g p
    refine .inr ⟨h,P,n,t,?_⟩
    simp only [action,reportEnding,p,Option.map_some,recover,inward_value,invoke_value,
      outward_value sorted g.upper t.2]

theorem action_cost (δ : ℕ) (o : Arms.Dag.Order I) (g : Guide A S L)
    (v : VerifiedPeriod A S L φ out) (bound : ∀ h, out.winner = some h → words h.plan ≤ 2*n) :
    (action o δ A (L \ S) (reportEnding out)).cost ≤
      50+2000*(o.axis.len+1)*(2*n+δ+1) := by
  cases p : out.winner with
  | none => simp only [action,reportEnding,p,Option.map_none];scalar_charges
  | some h =>
    have t := recover_cost o δ g v.final (v.won h p).fits
    have k := t.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (bound h p) δ) 1))
    simp only [action,reportEnding,p,Option.map_some]
    scalar_charges

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
