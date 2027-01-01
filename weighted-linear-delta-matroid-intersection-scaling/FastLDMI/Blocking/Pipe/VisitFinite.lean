import FastLDMI.Blocking.Pipe.VisitValid

/-! Finite replay of an arbitrary admissible suffix tree. The reserve is allocated from its shape alone. -/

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

theorem visit (g : Deck.Good A S L c.H okay step)
    (ctx : Context A S L c φ ψ)
    (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀)
    (m : units j₀.tree ≤ s₀.spare.length) :
    ∃ p, Visit A S L c step φ ψ s₀ j₀ p := by
  generalize e : j₀.tree = t
  induction t generalizing s₀ j₀ with
  | leaf =>
    rcases entry g u j.name.1 (j.peer u).1 with v|⟨_,_,_,_,z⟩
    · by_cases f : j₀.test c L = none
      · exact ⟨_,.empty v e f⟩
      obtain ⟨a,l,n⟩ := room ((units_pos _).trans_le m)
      obtain ⟨r,s,b⟩ := j.wipe u f n
      have q : 0 < (j₀.wipe s₀ a l).spare.length := by
        have t := s.space
        unfold units at m
        omega
      obtain ⟨_,_,_,_,w⟩ := flat g r b (s.names (j.peer u)) (j.flat e) q
      exact ⟨_,.flat v e f n w⟩
    exact ⟨_,.skip z⟩
  | fork k t₁ t₂ ih jh =>
    rcases entry g u j.name.1 (j.peer u).1 with v|⟨_,_,_,_,z⟩
    · have a := j.parts e
      obtain ⟨h,t,b⟩ := j.open u ctx a ((units_pos _).trans_le m)
      have n := room_first e m t
      obtain ⟨p,d⟩ := ih h b n rfl
      cases r : p.reply with
      | win plan => exact ⟨_,.win v e d r⟩
      | loss W =>
        have x := d.valid g ctx h b n
        have f := Report.toVerified x
        have y := Opened.next u ctx j a x t r
        obtain ⟨q,z⟩ := jh f.post y (room_second e m t f.growth) rfl
        exact ⟨_,.cont v e d r z⟩
    exact ⟨_,.skip z⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
