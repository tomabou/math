import FastLDMI.Blocking.Pipe.Tier.LitePlaybackRig

/-!
# Consuming the reply of a chip just once

A poll returns an optional message and a note list. A receive uses one
unsuccessful poll and one take. A send uses just one successful poll. A
final wait uses just one unsuccessful poll. The state, report and charge
come from the very same call. No past state must be read by an observer.
The clock uses the same directory-credit convention as the hardware.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}


def Short (u : Chip I K α β) :=
  ∀ m s, (u.poll m s).value.2.length ≤ 1 ∧ ∀ x, (u.take m s x).value.2.length ≤ 1

/-- Record storage by ordinary one-cell list operations. On installed
chips this recursion has at most one nonempty step. -/
def attach {A : Type} (tail : List A) : List A → Result (List A)
  | [] => ⟨tail,test1 + returnArgs 1⟩
  | x::xs =>
    let v := attach tail xs
    ⟨x::v.value,readNode 2 + callWith 2 + v.cost + push1 + returnArgs 1⟩

theorem attach_ok {A : Type} (tail : List A) {l : List A} (a : l.length ≤ 1) :
    (attach tail l).value = l ++ tail ∧ (attach tail l).cost ≤ Flow.watchPrice := by
  cases l with
  | nil => exact ⟨rfl,by simp only [attach];decide⟩
  | cons x l =>
    have : l = [] := by simpa using a
    subst l
    exact ⟨rfl,by simp only [attach];decide⟩

def store {A : Type} (notes : List A) (bill : ℕ) (tail : Result (List A)) :=
  let v := attach tail.value notes
  Result.mk v.value (bill+v.cost+tail.cost)

theorem store_ok {A : Type} {l : List A} (a : l.length ≤ 1)
    (bill : ℕ) (t : Result (List A)) :
    (store l bill t).value = l ++ t.value ∧
      (store l bill t).cost ≤ bill+Flow.watchPrice+t.cost := by
  obtain ⟨e,f⟩ := attach_ok t.value a
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add_left f _) _⟩

def receiveCharge (u : Chip I K α β) (s t : u.State) (a b : ℕ) :=
  a + dispatchTime + Credit.settled (u.bank s) (u.bank t) b + dispatchTime + inputThen

def sendCharge (u : Chip I K α β) (s t : u.State) (e : Spool.Pulse I β.Wire) (a : ℕ) :=
  Credit.settled (u.bank s) (u.bank t) a + dispatchTime + outputThen +
    (if e.message.isSome then returnArgs 1 else pass1)

inductive Line (u : Chip I K α β) (M : Station.Inbox I K) :
    u.State → List α.Wire → List β.Wire → Bool → Result (List u.Note) → Prop
  | wait {s d a} :
      u.poll M s = ⟨(none,d),a⟩ →
      Line u M s [] [] false ⟨[],a + dispatchTime + finalWait⟩
  | receive {s t x xs ys w d l a b r} :
      u.poll M s = ⟨(none,d),a⟩ →
      u.take M s x = ⟨(t,l),b⟩ →
      Line u M t xs ys w r →
      Line u M s (x::xs) ys w (store l (receiveCharge u s t a b) r)
  | send {s t e xs ys w l a r} :
      u.poll M s = ⟨(some (e,t),l),a⟩ →
      Line u M t xs ys w r →
      Line u M s xs (optPush e.message ys) w (store l (sendCharge u s t e a) r)
  | hit {s t e y l a} :
      u.poll M s = ⟨(some (e,t),l),a⟩ → e.message = some y →
      Line u M s [] [y] true (store l (sendCharge u s t e a) ⟨[],0⟩)

theorem need {s fn} (h : u.driver M s = .need fn) :
    (u.poll M s).value.1 = none ∧ fn = fun x => (u.take M s x).value.1 := by
  unfold Chip.driver materialize at h
  dsimp only at h
  split at h
  · contradiction
  next e => exact ⟨e,(Act.need.inj h).symm⟩

theorem give {s e t} (h : u.driver M s = .give e t) :
    (u.poll M s).value.1 = some (e,t) := by
  unfold Chip.driver materialize at h
  dsimp only at h
  split at h
  · next v =>
      obtain ⟨rfl,rfl⟩ := Act.give.inj h
      exact v
  contradiction

theorem issued {A B : Type} (r : Result (A × B)) {a : A} (d : r.value.1 = a) :
    r = ⟨(a,r.value.2),r.cost⟩ := by subst a;rfl

theorem input_fee {s fn} (h : u.driver M s = .need fn) (x : α.Wire) :
    u.eventFee M (.receive s x) =
      receiveCharge u s (u.take M s x).value.1 (u.poll M s).cost (u.take M s x).cost
        + Flow.watchPrice := by
  simp only [Chip.eventFee,Chip.pollFee,(need h).1]
  rfl

theorem output_fee {s e t} (h : u.driver M s = .give e t) :
    u.eventFee M (.send s e) =
      sendCharge u s t e (u.poll M s).cost + Flow.watchPrice := by
  simp only [Chip.eventFee,Chip.pollFee,give h]
  rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
