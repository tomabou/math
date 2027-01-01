import FastLDMI.Numeric.Dispatch.StageExec
import FastLDMI.Numeric.Dispatch.Motions

/-!
# The proof record of a stage

The report, accepted width and bill are annotations of an actual execution.
The decision procedure does not read these annotations. Progress in the
tail is measured by live terminals, vertices and a single stopped flag.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling Machine

structure Event where
  bill : Bill
  report : Report
  width : ℕ

namespace Engine

variable {I K X : Type} [Fintype I] [DecidableEq I] [Field K] {t m : ℕ}
    {E : Engine t m I K X} {x v y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window} {z : Zone} {P : Mask m}
    {q : Bill} {r : Report} {route : Route m} {δ : ℕ}

structure Fact (E : Engine t m I K X) (b : I → ℤ) (w : Window)
    (x y : Node t m X) (route : Route m) (e : Event) : Prop where
  events : Snapshot.Interval b (E.snap x) (E.snap y) e.bill
  kept : y.tree.verts ⊆ x.tree.verts
  flags : E.flagged w.zone y
  paid : e.bill.rent = (E.live y).card * e.width
  bound : ∀ L, w.zone.cap = some L → e.width ≤ L
  closing : route ≠ .again → e.width = 0 ∧ e.bill.up + e.bill.down ≤ Fintype.card I
  exit : route = .cut ↔ ¬w.zone.stay E.data.M w.initial (E.live y).card
  special : ∀ P, route = .special P → Query E.data y.tree (E.face y) P true none
  progress : route = .again → (E.live y).card < (E.live x).card ∨ 0 < e.width
  high : w.zone.high = true →
    (∃ S, Trace E.data S start e.report) ∧
    (E.live x).card = 2*e.report.gains + (E.live y).card ∧
    e.report.flips ≤ e.bill.up + e.bill.down ∧
    (route = .again → e.width = 1)
  tail : w.zone.high = false → route = .again →
    (E.live y).card < (E.live x).card ∨
    ((E.face x).chart.stopped ∧ (w.zone.cap = some e.width ∨
      y.tree.verts.card < x.tree.verts.card ∨ ¬(E.face y).chart.stopped))

theorem Fact.live {e : Event} (p : E.Fact b w x y route e) : E.live y ⊆ E.live x :=
  p.events.counts.1

theorem Receipt.rewrite (p : E.Receipt b z x v q r)
    (tree : y.tree = v.tree) (eq : E.face y = E.face v) : E.Receipt b z x y q r := by
  have snap' : E.snap y = E.snap v := by rw [snap,snap,eq,tree]
  have live' : E.live y = E.live v := by rw [Engine.live,Engine.live,eq]
  refine ⟨by rw [snap']; exact p.events,p.fixed,p.billed,by rw [tree]; exact p.kept,
    ?_,?_,?_,?_,p.flips⟩
  · rw [flagged,eq]; exact p.flags
  · rw [live',eq]; exact p.stopped
  · rw [live']; exact p.failed
  · rw [eq]; exact p.batch

theorem System.trace (s : E.System A b) (g : E.Good x A b)
    (p : E.Receipt b z x v q r) (h : z.high = true) :
    (∃ S, Trace E.data S start r) ∧ (E.live x).card = 2*r.gains + (E.live v).card := by
  have tr := (p.batch h).batch s.four
  exact ⟨⟨_,tr.trace s.layout g.valid.lower.nonneg⟩,tr.live⟩

theorem System.fixed (s : E.System A b) (g : E.Good x A b)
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

theorem System.moved {j : Bill} (s : E.System A b) (g : E.Good x A b)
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

end Engine
end FastLDMI.Numeric.Dispatch
