import FastLDMI.Blocking.Pipe.Decided

/-! Rank-zero and rank-one suffix pairs. The chosen slope can be computed by two scans and one division by an explicitly nonzero entry. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}
variable [DecidableEq K]
omit [Fintype I]

def spot (o : Arms.Dag.Order I) (H : Finset I) (x : I → K) :=
  o.last H (offer x) (offer x)

def slope (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) : K :=
  match spot o H x with
  | none => 0
  | some i => y i / x i

def reduce (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :=
  y - slope o H x y • x

def First (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :=
  spot o H x ≠ none ∨ spot o H y = none

theorem spot_none : spot o H x = none ↔ Blank H x := o.quiet _ _

theorem spot_lit (v : spot o H x ≠ none) : Signal H x := by
  cases e : spot o H x with
  | none => exact (v e).elim
  | some i =>
    have t := (o.high _ _ _).mp e
    exact ⟨_,t.1,t.2.1⟩

theorem slope_ok (f : Flat H x y) (v : First o H x y) :
    Blank H (reduce o H x y) := by
  intro j m
  cases e : spot o H x with
  | none =>
    have w := v.resolve_left (fun q => q e)
    simp [reduce,slope,e,spot_none.mp w _ m]
  | some i =>
    have t := (o.high _ _ _).mp e
    have a : Along H x y := f.elim id (fun g => g.rev ⟨_,t.1,t.2.1⟩)
    obtain ⟨c,u⟩ := a
    simp [reduce,slope,e,u i t.1,u j m,mul_div_cancel_right₀ _ (show x i ≠ 0 from t.2.1)]

theorem slope_null (v : spot o L (reduce o H x y) = none) :
    Along L x y :=
  ⟨slope o H x y,fun i m => sub_eq_zero.mp (spot_none.mp v _ m)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
