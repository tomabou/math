import FastLDMI.Audit.Outside.Stream

/-!
# Pulling one wire

None of the four rules branches on a report or a price. Registration of
a note frame uses the `logEvent` part of `inputThen` or `outputThen`.
The scalar stores in that frame are paid by the tail-invariant cost of
`attach`. The continuation merely specifies the order in which the
resulting handles are threaded when the stack returns.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}


def emit {A B : Type} (f : A → A) (l : List B) (p : A × List B) :=
  (f p.1,(attach p.2 l).value)

inductive One (u : Chip I K α β) (M : Station.Inbox I K) (c : Stream α.Wire) :
    c.State × u.State → Option (β.Wire × (c.State × u.State)) →
    (c.Trace × List u.Note → c.Trace × List u.Note) → ℕ → Prop
  | wait {s t d a f k} :
      u.poll M t = ⟨(none,d),a⟩ → c.Step s none f k →
      One u M c (s,t) none (Prod.map f id) (k+(a+dispatchTime+finalWait))
  | take {s t d a x s' f k t' l b o g m} :
      u.poll M t = ⟨(none,d),a⟩ → c.Step s (some (x,s')) f k →
      u.take M t x = ⟨(t',l),b⟩ →
      One u M c (s',t') o g m →
      One u M c (s,t) o (emit f l ∘ g)
        (k+receiveCharge u t t' a b+(attach [] l).cost+m)
  | skip {s t e t' l a o g m} :
      u.poll M t = ⟨(some (e,t'),l),a⟩ → e.message = none →
      One u M c (s,t') o g m →
      One u M c (s,t) o (emit id l ∘ g)
        (sendCharge u t t' e a+(attach [] l).cost+m)
  | give {s t e t' y l a} :
      u.poll M t = ⟨(some (e,t'),l),a⟩ → e.message = some y →
      One u M c (s,t) (some (y,(s,t'))) (emit id l)
        (sendCharge u t t' e a+(attach [] l).cost)

def through (u : Chip I K α β) (M : Station.Inbox I K) (c : Stream α.Wire) : Stream β.Wire :=
  ⟨c.State × u.State,c.Trace × List u.Note,One u M c⟩
variable {c : Stream α.Wire}

theorem fixed (d : Fixed c) : Fixed (through u M c) := by
  unfold Fixed through
  dsimp only
  intro s x y f g k m h j
  induction h generalizing y g m with
  | wait a b =>
    cases j with
    | wait p q =>
      rw [a] at p
      cases p
      obtain ⟨_,rfl,rfl⟩ := d b q
      exact ⟨rfl,rfl,rfl⟩
    | take p q => cases (d b q).1
    | skip p | give p => rw [a] at p;cases p
  | take a b v h ih =>
    cases j with
    | wait p q => cases (d b q).1
    | take p q e k =>
      rw [a] at p
      cases p
      obtain ⟨j,rfl,rfl⟩ := d b q
      cases j
      rw [v] at e
      cases e
      obtain ⟨rfl,rfl,rfl⟩ := ih k
      exact ⟨rfl,rfl,rfl⟩
    | skip p | give p => rw [a] at p;cases p
  | skip a b h ih =>
    cases j with
    | wait p | take p => rw [a] at p;cases p
    | skip p q e =>
      rw [a] at p
      cases p
      obtain ⟨rfl,rfl,rfl⟩ := ih e
      exact ⟨rfl,rfl,rfl⟩
    | give p q =>
      rw [a] at p
      cases p
      rw [b] at q
      cases q
  | give a b =>
    cases j with
    | wait p | take p => rw [a] at p;cases p
    | skip p q =>
      rw [a] at p
      cases p
      rw [b] at q
      cases q
    | give p q =>
      rw [a] at p
      cases p
      rw [b] at q
      cases q
      exact ⟨rfl,rfl,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
