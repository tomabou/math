import FastLDMI.Blocking.Pipe.DispatchBound

/-! Composable finite instruction fragments for certifying individual drivers. A path ending in a winning output never needs the continuation after that output. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

inductive Ride (p : Driver I A O S) :
    S → List A → List O → S → Bill I → Prop where
  | stay {s} : Ride p s [] [] s .empty
  | take {s x xs f ys t a} :
      p s = .need f → Ride p (f x) xs ys t a → Ride p s (x::xs) ys t (Bill.tick.join a)
  | give {s e r xs ys t a} :
      p s = .give e r → Ride p r xs ys t a →
      Ride p s xs (e.message.toList ++ ys) t (e.bill.join a)

theorem Ride.join (h : Ride p s xs ys t a) (g : Ride p t us zs r b) :
    Ride p s (xs++us) (ys++zs) r (a.join b) := by
  induction h with
  | stay => simpa
  | take e _ ih => rw [List.cons_append,Bill.assoc];exact .take e (ih g)
  | give e _ ih => rw [List.append_assoc,Bill.assoc];exact .give e (ih g)

theorem Ride.chain (h : Ride p s xs ys t a) (g : Row p t us zs win b) :
    Row p s (xs++us) (ys++zs) win (a.join b) := by
  induction h with
  | stay => simpa
  | take e _ ih => rw [List.cons_append,Bill.assoc];exact .take e (ih g)
  | give e _ ih => rw [List.append_assoc,Bill.assoc];exact .give e (ih g)

theorem Ride.endAt (h : Ride p s xs ys t a) (e : p t = .need f) :
    Row p s xs ys false a := by simpa using h.chain (.wait e)

def Fragment (p : Driver I A O S) (s : S) (xs : List A) (ys : List O)
    (win : Bool) (t : S) (a : Bill I) : Prop :=
  if win then Row p s xs ys true a else Ride p s xs ys t a

@[simp] theorem fragment_false : Fragment p s xs ys false t a ↔ Ride p s xs ys t a := Iff.rfl

@[simp] theorem fragment_true : Fragment p s xs ys true t a ↔ Row p s xs ys true a := Iff.rfl

theorem Ride.more (h : Ride p s xs ys t a) (g : Fragment p t us zs win r b) :
    Fragment p s (xs++us) (ys++zs) win r (a.join b) := by
  cases win with
  | true => exact h.chain g
  | false => exact h.join g

theorem Fragment.need (e : p s = .need f) (h : Fragment p (f x) xs ys win t a) :
    Fragment p s (x::xs) ys win t (Bill.tick.join a) := by
  cases win with
  | true => exact Row.take e h
  | false => exact Ride.take e h

theorem Fragment.emit (l : p s = .give e r) (h : Fragment p r xs ys win t a) :
    Fragment p s xs (e.message.toList++ys) win t (e.bill.join a) := by
  cases win with
  | true => exact Row.give l h
  | false => exact Ride.give l h

end FastLDMI.Blocking.Route.Pipe.Spool
