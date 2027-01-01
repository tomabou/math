import FastLDMI.Blocking.Pipe.Pulses

/-! A bounded burst, stopped either by shortage of input or by spending its local allowance. The allowance is tallied online, not guessed from the answer. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

inductive Burst (p : Driver I A O S) (L : ℕ) :
    ℕ → Finset I → S → List A → S → List A → List O → Bool → Bill I → Prop where
  | stop {C s xs} : Burst p L 0 C s xs s xs [] true .empty
  | idle {C s f n} : p s = .need f → Burst p L (n+1) C s [] s [] [] false .empty
  | take {C s f x xs t us ys n hard a} :
      p s = .need f → Burst p L n C (f x) xs t us ys hard a →
      Burst p L (n+1) C s (x::xs) t us ys hard (Bill.tick.join a)
  | give {C s r e xs t us ys n hard a} :
      p s = .give e r →
      Burst p L (n+1-e.bill.gas L C) (e.bill.stock C) r xs t us ys hard a →
      Burst p L (n+1) C s xs t us (e.message.toList ++ ys) hard (e.bill.join a)

theorem burst_exists (p : Driver I A O S) (L n : ℕ) (C : Finset I) (s : S) (xs : List A) :
    ∃ t us ys hard a, Burst p L n C s xs t us ys hard a := by
  induction n using Nat.strong_induction_on generalizing C s xs with
  | h n ih =>
    cases n with
    | zero => exact ⟨_,_,_,_,_,.stop⟩
    | succ n =>
      cases h : p s with
      | need f =>
        cases xs with
        | nil => exact ⟨_,_,_,_,_,.idle h⟩
        | cons x xs =>
          obtain ⟨_,_,_,_,_,q⟩ := ih n (Nat.lt_succ_self _) C (f x) xs
          exact ⟨_,_,_,_,_,.take h q⟩
      | give e r =>
        have f := (e.price L C).1
        obtain ⟨_,_,_,_,_,q⟩ := ih (n+1-e.bill.gas L C) (by omega) (e.bill.stock C) r xs
        exact ⟨_,_,_,_,_,.give h q⟩

theorem Burst.unique {hard' : Bool} (h : Burst p L n C s xs t us ys hard a)
    (g : Burst p L n C s xs r vs zs hard' b) :
    t=r ∧ us=vs ∧ ys=zs ∧ hard=hard' ∧ a=b := by
  induction h generalizing r vs zs hard' b with
  | stop => cases g;exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | idle k =>
    cases g with
    | idle => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | give l => rw [k] at l; contradiction
  | take k _ ih =>
    cases g with
    | give l => rw [k] at l; contradiction
    | take l z =>
      rw [k] at l
      cases l
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | give k _ ih =>
    cases g with
    | take l | idle l => rw [k] at l; contradiction
    | give l z =>
      rw [k] at l
      cases l
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end FastLDMI.Blocking.Route.Pipe.Spool
