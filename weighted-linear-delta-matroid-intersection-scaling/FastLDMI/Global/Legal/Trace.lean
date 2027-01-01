import FastLDMI.Global.Legal.Access

/-! # Local receipts need only the layout and the charge -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

variable {r : Report} {route : Route m}

theorem Dimensions.trace (s : E.Dimensions) (g : E.Good x A b)
    (p : E.Receipt b z x v q r) (h : z.high = true) :
    (∃ S, Trace E.data S start r) ∧ (E.live x).card = 2*r.gains + (E.live v).card := by
  have tr := (p.batch h).batch s.four
  exact ⟨⟨_,tr.trace s.layout g.valid.lower.nonneg⟩,tr.live⟩

theorem Dimensions.fixed (s : E.Dimensions) (g : E.Good x A b)
    (p : E.Receipt b w.zone x v q r)
    (cut : route = .cut ↔ ¬w.zone.stay E.data.M w.initial (E.live v).card)
    (special : ∀ P, route = .special P → Query E.data v.tree (E.face v) P true none)
    (again : route = .again → w.zone.high = false ∧ (E.live v).card < (E.live x).card) :
    E.Fact b w x v route ⟨q,r,0⟩ := by
  refine ⟨p.events,p.kept,p.flags,?_,fun _ _ => Nat.zero_le _,fun _ => ⟨rfl,p.billed⟩,
    cut,special,fun a => Or.inl (again a).2,?_,fun _ a => Or.inl (again a).2⟩
  · simp [p.fixed]
  · intro h
    obtain ⟨tr,l⟩ := s.trace g p h
    refine ⟨tr,l,(p.flips h).ge,fun active => ?_⟩
    have := (again active).1
    simp [h] at this

theorem Dimensions.moved {j : Bill} (s : E.Dimensions) (g : E.Good x A b)
    (p : E.Receipt b w.zone x v q r)
    (h : E.Motion b w.zone v y j δ)
    (inRange : w.zone.stay E.data.M w.initial (E.live v).card)
    (choose : ¬(w.zone.high = false ∧ (E.live v).card < (E.live x).card))
    (unit : w.zone.high = true → w.zone.cap = some 1) :
    E.Fact b w x y .again ⟨q.add j,r,δ⟩ := by
  refine ⟨p.events.trans h.events,h.kept.trans p.kept,h.flags,?_,h.upper,
    fun ne => False.elim (ne rfl),?_,by simp,fun _ => Or.inr h.pos,?_,?_⟩
  · simp [Bill.add,p.fixed,h.paid,h.live]
  · simp [h.live,inRange]
  · intro hi
    obtain ⟨tr,l⟩ := s.trace g p hi
    refine ⟨tr,by rw [h.live]; exact l,?_,fun _ => ?_⟩
    · have := p.flips hi
      simp only [Bill.add]
      omega
    · have := h.pos
      have := h.upper 1 (unit hi)
      change δ = 1
      omega
  · intro lo _
    have eq := le_antisymm (card_le_card p.live) (Nat.le_of_not_lt (fun k => choose ⟨lo,k⟩))
    exact Or.inr ⟨p.failed lo eq,h.progress.imp_right (fun k =>
      k.imp_left (fun l => Nat.lt_of_lt_of_le l (card_le_card p.kept)))⟩

end
end FastLDMI.Numeric.Dispatch.Engine
