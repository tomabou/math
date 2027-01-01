import FastLDMI.Blocking.Pipe.Certain

/-! A failed search extends the anchor's color. Every actual lower charge is tracked even through groups skipped in the present suffix. -/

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

namespace Deck
variable {δ : Deck I X}

variable {Y : Type} {y₀ y₁ y₂ : Y} {okay : Y → Prop} {reply : Reply I K}

variable {step : Child X Y I K} [DecidableEq K]
    {t₀ t₁ t₂ : Lane.Tree I}

structure Verdict (A : I → I → K) (S L : Finset I) (δ : Deck I X)
    (okay : Y → Prop) (b : Memo X I K) (s : Y) (x : I → K)
    (p : Option (Plan I K)) (R : Finset I) : Prop where
  sound : Sound A S L δ b
  state : okay s
  correct : Answer A S L b δ.anchor x (b.val δ.anchor) R p
  bound : Limited δ L x R

omit [DecidableEq K] in
theorem Verdict.pad (w : Verdict A S L δ okay b₀ y₀ x ans R)
    (v : U ⊆ b₀.hold δ.anchor) (m : Limited δ L x U) : Verdict A S L δ okay b₀ y₀ x ans (U ∪ R) := by
  have j := w.sound
  have d : Answer A S L b₀ δ.anchor x (b₀.val δ.anchor) (U ∪ R) ans := by
    cases ans with
    | none => exact ⟨union_subset v w.correct.1,w.correct.2⟩
    | some =>
      have m := won (x:=x) j.live j.valid j.ready w.correct (fun _ _ => rfl)
      exact m.down (union_subset_union v Subset.rfl)
  exact ⟨w.sound,w.state,d,m.union w.bound⟩


theorem deliver (r : Good A S L δ.H okay step) (w : Sound A S L δ b₀)
    (v : okay y₀) (z : δ.scan b₀ x = none)
    (p : step y₀ tag δ.anchor (erase δ.H x) (b₀.val δ.anchor) y₁ reply R) :
    Verdict A S L δ okay (commit b₀ δ.anchor reply) y₁ x (planOf reply) R := by
  obtain ⟨a,b,c⟩ := r.returns _ v _ _ _ _ _ _ _
    (fun _ m => if_pos m) w.blank (w.valid.line w.ready) p
  obtain ⟨l,e⟩ := Memo.finish w.live w.diag w.valid w.ready w.blank (w.done z) b c
  refine ⟨w.mono commits l,a,?_,Limited.low w c⟩
  rw [w.anchor commits]
  exact e.down subset_union_right

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
