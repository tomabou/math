import FastLDMI.Numeric.Dispatch.Stage

/-!
# The finite stage loop of a price period

The local termination measure uses a feasible competitor and the budget
of the *current prefix*. The clock is not stopped by this measure. Each
loop test reads the route tag returned by the stage. The book in the
proof annotates exactly the stages of a finite execution.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling Machine

def bill : List Event → Bill
  | [] => .zero
  | e::es => e.bill.add (bill es)

namespace Engine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)

inductive Loop (w : Window) : Node t m X → Node t m X → Route m → Clock → Prop where
  | stop {x y r a} (step : E.Stage w x y r a) (done : r ≠ .again) :
      Loop w x y r (a+Clock.fields 1 1 1)
  | next {x v y r a c} (step : E.Stage w x v .again a) (tail : Loop w v y r c) :
      Loop w x y r (a+Clock.fields 1 1 1+c)

variable {E} {x v y u : Node t m X} {w : Window} {r k : Route m} {a c : Clock}

theorem Loop.unique (det : Deterministic E.op)
    (p : E.Loop w x y r a) (q : E.Loop w x u k c) :
    y = u ∧ r = k ∧ a = c := by
  induction p generalizing u k c with
  | stop h done =>
    cases q with
    | stop j =>
      obtain ⟨rfl,rfl,rfl⟩ := h.unique det j
      exact ⟨rfl,rfl,rfl⟩
    | next j _ => exact False.elim (done (h.unique det j).2.1)
  | next h _ ih =>
    cases q with
    | stop j done => exact False.elim (done (h.unique det j).2.1.symm)
    | next j tail =>
      obtain ⟨rfl,_,rfl⟩ := h.unique det j
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

variable [Fintype I] [DecidableEq I] [Field K] {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {es : List Event} {e : Event} {q : Bill} {base : Node t m X}

inductive Book (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K) (b : I → ℤ)
    (w : Window) : Node t m X → Node t m X → Route m → Clock → List Event → Prop where
  | stop {x y r a e}
      (active : E.Current A b w x) (step : E.Stage w x y r a)
      (ok : E.Normal y A b) (p : E.Fact b w x y r e) (done : r ≠ .again) :
      Book E A b w x y r (a+Clock.fields 1 1 1) [e]
  | next {x v y r a c e es}
      (active : E.Current A b w x) (step : E.Stage w x v .again a)
      (p : E.Fact b w x v .again e) (tail : Book E A b w v y r c es) :
      Book E A b w x y r (a+Clock.fields 1 1 1+c) (e::es)

namespace Book

variable (p : E.Book A b w x y r a es)
include p

theorem loop : E.Loop w x y r a := by
  induction p with
  | stop _ step _ _ done => exact .stop step done
  | next _ step _ _ ih => exact .next step ih

theorem start : E.Current A b w x := by cases p <;> assumption

theorem endstate : E.Normal y A b := by
  induction p with
  | stop _ _ h => exact h
  | next _ _ _ _ ih => exact ih

theorem events : Snapshot.Interval b (E.snap x) (E.snap y) (bill es) := by
  induction p with
  | stop _ _ _ h => exact h.events.trans (.empty _)
  | next _ _ h _ ih => exact h.events.trans ih

theorem live : E.live y ⊆ E.live x := p.events.counts.1

theorem kept : y.tree.verts ⊆ x.tree.verts := by
  induction p with
  | stop _ _ _ h => exact h.kept
  | next _ _ h _ ih => exact ih.trans h.kept

theorem finished : (r = .cut ∧ ¬w.zone.stay E.data.M w.initial (E.live y).card) ∨
    ∃ P, r = .special P ∧ Query E.data y.tree (E.face y) P true none := by
  induction p with
  | @stop _ _ r _ _ _ _ _ h done =>
    cases r with
    | again => exact False.elim (done rfl)
    | cut => exact Or.inl ⟨rfl,h.exit.mp rfl⟩
    | special P => exact Or.inr ⟨_,rfl,h.special P rfl⟩
  | next _ _ _ _ ih => exact ih

/-- A single final search can leave the range. Keep the state just before
that search so that the survival inequality still applies to the prefix. -/
theorem before_last :
    ∃ u q, E.Current A b w u ∧ Snapshot.Interval b (E.snap x) (E.snap u) q ∧
      (bill es).spent ≤ q.spent + Fintype.card I ∧
      (E.snap u).potential b ≤ (E.snap y).potential b + 4*(Fintype.card I : ℤ) := by
  induction p with
  | @stop x y r a e act _ _ f done =>
    obtain ⟨width,paid⟩ := f.closing done
    have eq := f.events.potential_eq
    have rent := f.paid
    rw [width,Nat.mul_zero] at rent
    refine ⟨x,_,act,.empty _,?_,?_⟩
    · simp only [bill,Bill.add,Bill.spent,Bill.zero]
      omega
    · omega
  | next _ _ f _ ih =>
    obtain ⟨u,q,act,h,cost,eq⟩ := ih
    refine ⟨_,_,act,f.events.trans h,?_,eq⟩
    simp only [bill,Bill.add_spent]
    omega

end Book

structure Active (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K) (b : I → ℤ)
    (w : Window) (base x : Node t m X) (q : Bill) : Prop where
  valid : E.Good base A b
  fresh : ∀ i, ((E.face base).marks i).seen = none
  initial : w.initial = (E.live base).card
  current : E.Current A b w x
  part : Snapshot.Interval b (E.snap base) (E.snap x) q

theorem Active.next (act : E.Active A b w base x q) (ok : E.Normal y A b)
    (f : E.Fact b w x y .again e) :
    E.Active A b w base y (q.add e.bill) :=
  ⟨act.valid,act.fresh,act.initial,act.current.next ok f,act.part.trans f.events⟩

def limit (E : Engine t m I K X) (base : Node t m X) (b : I → ℤ) (d : Finset I) :=
  (33*((E.snap base).cost b d - (E.snap base).potential b) + 268*(E.n : ℤ)).toNat

theorem Active.bounded (s : E.System A b) (act : E.Active A b w base x q)
    {d : Finset I} (ok : Complete A d) :
    q.spent ≤ E.limit base b d := by
  have st : 63*(E.snap base).live.card ≤ 64*(E.snap x).live.card := by
    have := act.current.inside.1
    rw [act.initial] at this
    exact this
  have cost := act.part.charge s.pairs act.fresh st
    act.valid.valid.certified act.current.normal.valid.certified.realization
  have drift := Snapshot.cost_drift b d (x:=E.snap base) (y:=E.snap x)
    (fun i => by have := (act.part.displacement act.fresh i).1; omega)
  have last := act.current.normal.valid.certified.full d (by rw [realization_empty]; exact ok)
  change (E.snap x).potential b ≤ (E.snap x).cost b d at last
  have card := (card_le_univ d).trans s.pairs
  unfold limit
  omega

theorem System.loop (s : E.System A b) (start : E.Active A b w base x q) :
    ∃ y r a es, E.Book A b w x y r a es := by
  obtain ⟨d,ok⟩ := start.valid.valid.feasible
  let fuel (x : Node t m X) (q : Bill) := E.limit base b d - q.spent + (E.live x).card
  suffices go : ∀ k, ∀ x q, E.Active A b w base x q → fuel x q < k →
      ∃ y r a es, E.Book A b w x y r a es from
    go _ x q start (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro x q act bad; omega
  | succ k ih =>
    intro x q act remaining
    obtain ⟨v,r,a,e,step,n,p⟩ := s.stage act.current
    by_cases endNow : r ≠ .again
    · exact ⟨v,r,_,_,.stop act.current step n p endNow⟩
    have eq := Classical.byContradiction endNow
    subst r
    have next := act.next n p
    have room := next.bounded s ok
    have le := card_le_card p.live
    have decrease : fuel v (q.add e.bill) < k := by
      unfold fuel at remaining ⊢
      rw [Bill.add_spent] at room ⊢
      rcases p.progress rfl with consumed|moved
      · omega
      · have rise := Nat.mul_pos next.current.pos moved
        rw [← p.paid] at rise
        have : 0 < e.bill.spent := by unfold Bill.spent; omega
        omega
    obtain ⟨y,r,c,es,tail⟩ := ih v _ next decrease
    exact ⟨y,r,_,_,.next act.current step p tail⟩

end Engine
end FastLDMI.Numeric.Dispatch
