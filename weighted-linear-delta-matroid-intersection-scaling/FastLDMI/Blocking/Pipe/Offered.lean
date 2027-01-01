import FastLDMI.Blocking.Pipe.Entered

/-! One processor-A request, including gate suppression and exact first-success truncation. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

theorem offer {n : ℕ} (h : Print (inspect A T c) (toll φ) (.notify φ z₀ j)
    sz 0 (.idle ψ z₁) n) :
    Offered A T c φ z₀ j sz false ψ z₁ := by
  obtain ⟨a,l,r,f,d⟩ := h.scatter
  refine ⟨Bill.tick.join a,?_,?_,?_,?_⟩
  · exact Ride.take (f:=.notify φ z₀) rfl l
  · simp [Bill.join,Bill.tick,r]
  · simp [Bill.join,Bill.tick,f]
  simp only [Bill.join,Bill.tick]
  omega

theorem offer_prefix {n : ℕ} {d : I → I} {v : X → X}
    (h : Print (inspect A T c) (toll φ) (.notify φ z₀ j)
      sz 0 (.idle ψ z₁) n) (w : sz₁ <+: sz) (r : sz₁ ≠ []) :
    Offered A T c φ z₀ j sz₁ true d v := by
  obtain ⟨a,l,e,f,g⟩ := h.before w r
  refine ⟨Bill.tick.join a,?_,?_,?_,?_⟩
  · exact Row.take (f:=.notify φ z₀) rfl l
  · simp [Bill.join,Bill.tick,e]
  · simp [Bill.join,Bill.tick,f]
  simp only [Bill.join,Bill.tick]
  omega

theorem offer_skip (h : z₀ j.a = z₀ j.b) :
    Offered A T c φ z₀ j [.item j false] false φ z₀ :=
  offer (.mark (by simp [inspect,h]) .stop)

theorem offer_active (h : z₀ j.a ≠ z₀ j.b)
    (p : Lane.Ask c.row T c.H φ A j.x j.y tree (cluster T φ tree.visited))
    (s : Screened tree sz hit R) :
    Offered A T c φ z₀ j (.item j true :: sz) hit (over T φ tree.visited) (fuse z₀ j.a j.b) := by
  obtain ⟨m,g⟩ := ask_print p (fuse z₀ j.a j.b) 2
  have l : Print (inspect A T c) (toll φ) (.notify φ z₀ j)
      (.item j true::word X K tree) 0 (.idle (over T φ tree.visited) (fuse z₀ j.a j.b)) m :=
    .mark (by simp [inspect,h] <;> rfl) g
  cases hit with
  | false => rw [s.whole rfl];exact offer l
  | true =>
    exact offer_prefix l (List.cons_prefix_cons.mpr ⟨rfl,s.prior⟩) (by simp)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
