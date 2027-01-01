import FastLDMI.Blocking.Pipe.BelowRow

/-! Interface between an earlier interval and one suffix. The extra state allows the earlier interval to remember previous replies. A missing ticket is a new numerical name used only for this comparison. -/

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

abbrev Child (X Y I K : Type) :=
  Y → Option X → X → (I → K) → (I → K) → Y → Reply I K → Finset I → Prop

structure Good (A : I → I → K) (S L H : Finset I)
    (okay : Y → Prop) (step : Child X Y I K) : Prop where
  total : ∀ u, okay u → ∀ t a x y, Blank H x → Blank H y → Signal L y →
    ∃ v r R, step u t a x y v r R
  returns : ∀ u, okay u → ∀ t a x y v r R, Blank H x → Blank H y → Signal L y →
    step u t a x y v r R → okay v ∧ Correct A S (L \ H) x y R r ∧ R ⊆ L \ H

def Unique (step : Child X Y I K) :=
  ∀ u t a x y v r R w s T, step u t a x y v r R → step u t a x y w s T →
    v = w ∧ r = s ∧ R = T

variable [DecidableEq K]

def ground (o : Arms.Dag.Order I) (S : Finset I) : Child X Unit I K :=
  fun _ _ _ x y _ r R => r = source o S y x ∧ R = ∅

omit [LinearOrder X] in
omit [Fintype I] in
theorem ground_unique : Unique (ground (K:=K) (X:=X) o S) := by
  intro u t a x y v r R w s T p q
  exact ⟨rfl,p.1.trans q.1.symm,p.2.trans q.2.symm⟩

omit [LinearOrder X] in
theorem ground_good (h : Guide A S L) (v : L \ H = S) :
    Good A S L H (fun _ => True) (ground (X:=X) o S) := by
  refine ⟨fun u _ t a x y _ _ _ => ⟨(),_,_,rfl,rfl⟩,?_⟩
  intro u _ t a x y w r R _ b m p
  have n : Signal S y := by
    obtain ⟨i,g,f⟩ := m
    rw [←v]
    exact ⟨_,mem_sdiff.mpr ⟨g,fun z => f (b _ z)⟩,f⟩
  rw [v,p.1,p.2]
  exact ⟨trivial,(source_ok o h.upper n).swap,empty_subset _⟩

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
