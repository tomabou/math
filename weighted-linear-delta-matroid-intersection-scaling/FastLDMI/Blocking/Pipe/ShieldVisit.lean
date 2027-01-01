import FastLDMI.Blocking.Pipe.Shield

/-! Protection of as yet unseen inputs under an arbitrary nested traversal. -/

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

theorem Shield.confirm (h : Shield s₀ p₀.next) :
    Shield s₀ (p₀.confirm a₁ a₂ q₀).next := by
  cases q₀ <;> exact h.chain (.same rfl rfl rfl)

theorem Shield.seal (h : Shield s₀ p₀.next) :
    Shield s₀ ((p₀.seal T ψ a₁ a₂ U V).retire W).next := by
  rw [Notice.next_retire]
  exact h.confirm

theorem Shield.returnName (h : Shield s₀ p₀.next) :
    Shield s₀ (j₀.returnName A s₀ k p₀).next := by
  unfold Job.returnName
  split
  · exact h
  exact h.confirm

theorem Shield.open (n : 0 < s₀.spare.length) : Shield s₀ (j₀.load A s₀ k) := by
  obtain ⟨e,m,h⟩ := room n
  unfold Job.load
  split
  · exact .refl
  rw [h,List.headD_cons,List.tail_cons]
  exact .write h

theorem Visit.shield (g : Deck.Good A S L c.H okay step)
    (ctx : Context A S L c φ ψ) (p : Visit A S L c step φ ψ s₀ j₀ p₀)
    (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀)
    (n : units j₀.tree ≤ s₀.spare.length) : Shield s₀ p₀.next := by
  induction p with
  | skip w => apply Shield.seal;exact w.shield
  | empty => apply Shield.seal;exact Shield.refl
  | flat _ _ _ e w =>
    apply Shield.seal
    exact Shield.chain (.write e) w.shield
  | win l e x r ih =>
    have a := j.parts e
    have m := (units_pos _).trans_le n
    obtain ⟨d,t,b⟩ := j.open u ctx a m
    apply Shield.seal
    exact Shield.chain (.open m) (ih d b (room_first e n t))
  | cont l e p r q ih jh =>
    have a := j.parts e
    have m := (units_pos _).trans_le n
    obtain ⟨d,t,b⟩ := j.open u ctx a m
    have u₁ := room_first e n t
    have v := p.valid g ctx d b u₁
    have f := Report.toVerified v
    have y := Opened.next u ctx j a v t r
    have u₂ := room_second e n t f.growth
    apply Shield.seal
    apply Shield.returnName
    exact Shield.chain (.open m) ((ih d b u₁).chain (jh f.post y u₂))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
