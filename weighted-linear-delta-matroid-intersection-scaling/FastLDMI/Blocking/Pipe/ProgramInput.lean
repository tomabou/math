import FastLDMI.Blocking.Pipe.DeliveryOK

/-! Extending a trace by a newly licensed comparison. -/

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


theorem Admissible.open (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j) :
    Traced c (L \ S) (j.names F) courier {b with tape := j.start b.tape} := by
  have z := v.licenseB.extend (subset_insert j.a F)
  exact ⟨(t.access.extend v.licenseA).extend z,t.exposed.mono Packet.enlarges,
    (v.deposit (m:=fun _ => 0) u.ready t.active).used,
    (t.legal.admit u.ready v.licenseA).admit (u.ready.admit v.valA).1 z⟩

theorem Admissible.local (u : Receptive A S L c okay b)
    (v : Admissible c S L F b.tape j) :
    localNames c (L \ S) (j.names F) b.forecast =
      localNames c (L \ S) F b.forecast := by
  rw [Packet.names,local_fixed u.context.scheme (v.licenseB.extend (subset_insert j.a F)),
    local_fixed u.context.scheme v.licenseA]

def Required (c : Machine I X) (F : Finset X) (R : Finset I) :=
  ∀ i ∈ R, i ∈ c.H → c.ord (c.base i) ∈ F

theorem Admissible.supply (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j)
    (r : Required c F R) :
    SuppliedNames c b.forecast (j.start b.tape) (j.supply t₀) (j.names F) R := by
  refine ⟨⟨(v.open u t).active,?_⟩,Packet.left,Packet.right,v.ownA,v.ownB⟩
  intro i m z
  have a := r _ m z
  exact ⟨Packet.enlarges a,Packet.enlarges (t.exposed.known (u.context.scheme.later z) a)⟩

theorem Required.sub (r : Required c F R) (p : V ⊆ R) :
    Required c F V := fun _ m => r _ (p m)

theorem Required.enlarge (r : Required c F R) (p : F ⊆ G) :
    Required c G R := fun _ m t => p (r _ m t)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
