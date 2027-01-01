import FastLDMI.Blocking.Pipe.Tier.NovelProfitLoss

/-! In all cases the increase in outgoing pairs is bounded by the increase in width. -/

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

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
open Conveyor

theorem old_letter (x : Reportable c T F s₁ (journal sink))
    (v : letter ∈ s₁.child.log) : letter.anchor ∈ s₁.listed :=
  (x.sent _ letter.y ⟨_,v,.inl ⟨rfl,rfl⟩⟩).1

theorem increment (x : Reportable c T F s₁ (journal sink))
    (h : Stage s₀ s₁ n₀)
    (e : s₁.child.log = s₀.child.log ++ ms) :
    expense r s₁ + s₀.demand Journal.meter ≤ expense r s₀ + s₁.demand Journal.meter := by
  have y : ∀ b ∈ ms, b.anchor ∈ s₁.listed :=
    fun b d => old_letter x (by rw [e];exact List.mem_append_right _ d)
  have m := Reader.propagate (r:=r) (ms:=s₀.child.log) h.listed y
  simp only [expense,Tape.demand,Journal.meter,e,List.countP_append]
  omega

theorem tight_increment {parent : TaskB I X K} {k : ℕ}
    (x : Reportable c T F p₀.next (journal sink))
    (h : Stage s₀ p₀.next n₀)
    (t : Tight (followB true A S L c) true c parent s₀ t₀ p₀ k) :
    expense r p₀.next + s₀.demand Journal.meter ≤
      expense r s₀ + p₀.next.demand Journal.meter := by
  obtain ⟨_,_,_,_,_,e,_⟩ := t
  exact increment x h e

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

