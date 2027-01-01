import FastLDMI.Blocking.Pipe.Tier.NovelAliases
import FastLDMI.Blocking.Pipe.Tier.NovelMerge

/-! Inside a worker only native identifiers and the two endpoints can pay for new output. -/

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

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

omit [Fintype I]

structure Pool (c : Machine I X) (T : Finset I) (O F : Finset X) : Prop where
  has : O ⊆ F
  own : ∀ i ∈ T, c.ord i ∈ F → c.ord i ∈ O

theorem Pool.extend (h : Pool c (L \ S) O F)
    (t : Admissible c S L F s₀ j) : Pool c (L \ S) O (j.names F) :=
  ⟨h.has.trans Packet.enlarges,fun i w e =>
    h.own _ w (t.licenseA.protect w ((t.licenseB.extend (subset_insert j.a F)).protect w e))⟩

theorem Pool.slim (h : Pool c (L \ S) O F)
    (u : Ready A S L c okay s₀)
    (v : Scheme (L \ S) c.H φ A)
    (t : SuppliedNames c φ s₀ q F R) :
    SuppliedNames c φ s₀ q (insert q.b (insert q.a O)) R := by
  refine ⟨⟨(insert_subset t.y (insert_subset t.x h.has)).trans t.active,?_⟩,
    mem_insert_of_mem (mem_insert_self ..),mem_insert_self ..,t.a,t.b⟩
  intro i w z
  have n := t.cover _ w z
  have m := v.later z
  exact ⟨mem_insert_of_mem (mem_insert_of_mem (h.own _ ((u.diag.roots _ m).1) n.1)),
    mem_insert_of_mem (mem_insert_of_mem (h.own _ (v.roots _ m).1 n.2))⟩

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

