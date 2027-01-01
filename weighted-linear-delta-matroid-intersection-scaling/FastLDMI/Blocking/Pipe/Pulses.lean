import FastLDMI.Blocking.Pipe.Spool

/-! One-way processors. A tick emits at most one message, asks for at most one column and marks at most one full transform. All lower information is postponed, so a wrong speculation still has a bounded next tick. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

structure Pulse (I O : Type) where
  message : Option O
  column : Option I
  whole : Bool

namespace Pulse
def bill (e : Pulse I O) : Bill I :=
  ⟨1,e.whole.toNat,match e.column with
    | none => ∅
    | some i => {i}⟩

theorem price (e : Pulse I O) (L : ℕ) (C : Finset I) :
    1 ≤ e.bill.gas L C ∧ e.bill.gas L C ≤ 1 + L*2 := by
  refine ⟨Bill.ticks_le L C e.bill,Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _⟩
  have c : e.bill.columns.card ≤ 1 := by
    simp only [bill]
    split <;> simp
  have p := card_le_card (sdiff_subset (t:=C) (s:=e.bill.columns))
  have h : e.bill.full ≤ 1 := by simp only [bill];cases e.whole <;> decide
  omega
end Pulse

inductive Act (I A O S : Type) where
  | need : (A → S) → Act I A O S
  | give : Pulse I O → S → Act I A O S

abbrev Driver (I A O S : Type) := S → Act I A O S

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}

/-- An ideal row of a pipeline. The success case ends at the exact message
responsible for the first lower success. No property of later ticks is used. -/
inductive Row (p : Driver I A O S) :
    S → List A → List O → Bool → Bill I → Prop where
  | wait {s f} : p s = .need f → Row p s [] [] false .empty
  | take {s f x xs ys win a} : p s = .need f → Row p (f x) xs ys win a →
      Row p s (x::xs) ys win (Bill.tick.join a)
  | give {s e t xs ys win a} : p s = .give e t → Row p t xs ys win a →
      Row p s xs (e.message.toList ++ ys) win (e.bill.join a)
  | hit {s e t y} : p s = .give e t → e.message = some y → Row p s [] [y] true e.bill

theorem Row.out (h : Row p s xs ys true a) : ys ≠ [] := by
  generalize eq : true = w at h
  induction h with
  | wait => contradiction
  | take _ _ ih => exact ih eq
  | give _ _ ih => simp [ih eq]
  | hit => simp

theorem Row.waits (h : Row p s [] ys win a) (m : p s = .need f) :
    ys = [] ∧ win = false ∧ a = .empty := by
  cases h with
  | wait => exact ⟨rfl,rfl,rfl⟩
  | give k _ | hit k _ => rw [m] at k; contradiction

end FastLDMI.Blocking.Route.Pipe.Spool
