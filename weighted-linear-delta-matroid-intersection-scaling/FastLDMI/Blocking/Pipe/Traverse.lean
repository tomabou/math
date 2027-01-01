import FastLDMI.Blocking.Pipe.Census

/-! The committed part of all layers, with exact matching of every next transcript to its sender's actual child state. -/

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

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {result : Journal X (Receiver X I K d.Queue) I K} {r₀ : Arrival X I K d.Queue}
    {rs₀ : List (Arrival X I K d.Queue)}

inductive Traversed (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (cap : ℕ) :
    Finset I → Finset I → ℕ → List (Finset I) →
      (d : Link X I K) → d.Queue → Finset I → Bool → List Census → Prop where
  | bottom {U width q R win} :
      Transcript (Link.bottom (K:=K) (X:=X) c.row S).child Journal.serial
        (Link.bottom c.row S).first q.log q R win →
      Traversed A S c μ p cap S U width [] (.bottom c.row S) q R win []
  | push {L U width H hs} {d : Link X I K} {b R win ys a loads} :
      Shipment A S L U (c.slab H) μ p width d b R win ys a →
      Traversed A S c μ p cap (L \ H) (U \ H) (grown U H width) hs d
        a.final.tape.child a.paid win loads →
      Traversed A S c μ p cap L U width (H :: hs)
        (d.push A S L (c.slab H) μ p) b R win (measured (d:=d) b.serial a :: loads)

variable {loads : List Census}

def Counted (cap : ℕ) (U : Finset I) (hs : List (Finset I)) (loads : List Census) :=
  loads.length = hs.length ∧ (∀ v ∈ loads, Census.controlled cap v) ∧
    (loads.map Census.marks).sum ≤ 4 * U.card

theorem Counted.cons {v : Census} (t : Counted cap (U \ H) hs loads)
    (z : Census.controlled cap v ∧ v.marks ≤ 4 * (U ∩ H).card) :
    Counted cap U (H :: hs) (v :: loads) := by
  obtain ⟨f,g,h⟩ := t
  obtain ⟨k,m⟩ := z
  refine ⟨by simp [f],fun _ r => (List.mem_cons.mp r).elim (fun e => e.symm ▸ k)
    (g _),?_⟩
  have w := card_sdiff_add_card_inter U H
  rw [List.map_cons,List.sum_cons]
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
