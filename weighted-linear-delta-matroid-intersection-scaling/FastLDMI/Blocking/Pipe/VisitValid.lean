import FastLDMI.Blocking.Pipe.Visit

/-! Every replay authenticates the actual return, its prefix charges, and all of its provisional obligations on failure. -/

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

theorem Visit.valid (g : Deck.Good A S L c.H okay step)
    (ctx : Context A S L c φ ψ)
    (p : Visit A S L c step φ ψ s₀ j₀ p₀)
    (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀)
    (m : units j₀.tree ≤ s₀.spare.length) :
    Issued A S L c okay φ s₀ j₀ p₀ := by
  induction p with
  | skip w => exact j.seal u ctx (j.bypass g u w) (Nat.zero_le _)
  | empty _ _ z => exact j.seal u ctx (j.empty u z) (Nat.zero_le _)
  | flat _ e v n p =>
    exact j.seal u ctx (j.returned g u e v n p) (Nat.le_add_left ..)
  | win _ e p r ih =>
    have a := j.parts e
    obtain ⟨h,t,b⟩ := j.open u ctx a ((units_pos _).trans_le m)
    have z := ih h b (room_first e m t)
    exact j.seal u ctx (Opened.win u ctx j a z t r) (by rw [Job.units e];omega)
  | cont _ e p r q ih jh =>
    have a := j.parts e
    obtain ⟨h,t,b⟩ := j.open u ctx a ((units_pos _).trans_le m)
    have z := ih h b (room_first e m t)
    have f := Report.toVerified z
    have y := Opened.next u ctx j a z t r
    have w := jh f.post y (room_second e m t f.growth)
    have d := f.growth.progress.chain (Report.toVerified w).growth.progress
    have l := Opened.cont u ctx j a z t r w
    exact j.seal u ctx (j.returnName d l (fun _ h => Job.owed h))
      (by rw [Job.units e];omega)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
