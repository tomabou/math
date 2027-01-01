import FastLDMI.Blocking.Pipe.Compare

/-! Correctness and termination of a root request with its already scheduled earlier policy. -/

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

theorem Compare.valid (g : Deck.Good A S L c.H okay step)
    (ctx : Context A S L c φ ψ) (p : Compare A S L c step φ ψ s₀ q p₀)
    (u : Ready A S L c okay s₀) (j : Supplied A S L c φ s₀ q)
    (m : units q.tree ≤ s₀.spare.length) :
    Delivered A S L c okay φ s₀ q p₀ := by
  cases p with
  | skip w =>
    exact j.seal u ctx ((w.valid g u j.x j.y).notice j.x j.y _) (Nat.zero_le _)
  | flat h e w =>
    exact j.seal u ctx ((w.valid g u j.x j.y (j.flat e)).notice j.x j.y _) (units_pos _)
  | win _ e n d r =>
    have a := j.division e
    obtain ⟨h,t,b⟩ := a.open u ctx n
    have z := d.valid g ctx h b (room_one e m t)
    exact j.seal u ctx (Initial.win u ctx a z t r) (by rw [Argument.units e];omega)
  | cont _ e n d r v =>
    have a := j.division e
    obtain ⟨h,t,b⟩ := a.open u ctx n
    have z := d.valid g ctx h b (room_one e m t)
    have f := Report.toVerified z
    have y := Initial.next u ctx j a z t r
    have w := v.valid g ctx f.post y (room_two e m t f.growth)
    have d := f.growth.progress.chain (Report.toVerified w).growth.progress
    exact j.seal u ctx (j.connect d (Initial.cont u ctx a z t r w))
      (by rw [Argument.units e];omega)

theorem compare_exists (g : Deck.Good A S L c.H okay step)
    (ctx : Context A S L c φ ψ) (u : Ready A S L c okay s₀)
    (j : Supplied A S L c φ s₀ q) (m : units q.tree ≤ s₀.spare.length) :
    ∃ p, Compare A S L c step φ ψ s₀ q p := by
  rcases entry g u j.x.1 j.y.1 with v|⟨_,_,_,_,z⟩
  · have r := (units_pos _).trans_le m
    cases e : q.tree with
    | leaf =>
      obtain ⟨_,_,_,_,w⟩ := flat g u j.x j.y (j.flat e) r
      exact ⟨_,.flat v e w⟩
    | fork k t₁ t₂ =>
      obtain ⟨a,l,n⟩ := room r
      have d := j.division e
      obtain ⟨h,t,b⟩ := d.open u ctx n
      have s := room_one e m t
      obtain ⟨p,w⟩ := visit g ctx h b s
      cases f : p.reply with
      | win plan => exact ⟨_,.win v e n w f⟩
      | loss W =>
        have x := w.valid g ctx h b s
        have y := Initial.next u ctx j d x t f
        have z := Report.toVerified x
        obtain ⟨_,o⟩ := visit g ctx z.post y (room_two e m t z.growth)
        exact ⟨_,.cont v e n w f o⟩
  exact ⟨_,.skip z⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
