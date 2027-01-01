import FastLDMI.HI.Run

/-!
# Shortest two-terminal support and the start-of-round table

The first run ends after the last possible support cardinality.
After success, a second bounded run ending immediately before the
shortest round returns the table without any copying at clock ticks.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [DecidableEq K] [Fintype T] [Fintype I] [Fintype R]
    {z : Schedule T I R} {A : Mat (Axes T I) K} {S : Session T I R K}
    {w v : Victory T I}

def Schedule.solve (z : Schedule T I R) (A : Mat (Axes T I) K) : Option (Victory T I) :=
  match z.run A (z.real.len+1) with
  | inl _ => none
  | inr w => some w

def Schedule.capture (z : Schedule T I R) (A : Mat (Axes T I) K) :
    Option (Victory T I × Session T I R K) :=
  match z.solve A with
  | none => none
  | some w =>
    match z.run A w.distance with
    | inl S => some (w,S)
    | inr _ => none

def Correct (A : Mat (Axes T I) K) : Option (Victory T I) → Prop
  | none => (plain A univ).stopped
  | some w => w.Valid A

def Captured (z : Schedule T I R) (A : Mat (Axes T I) K) :
    Option (Victory T I × Session T I R K) → Prop
  | none => (plain A univ).stopped
  | some (w,S) => w.Valid A ∧ S.round = w.distance ∧ Good z A S ∧ Paid S

omit [DecidableEq T] [DecidableEq I] [DecidableEq K] in
theorem Victory.Valid.count (h : w.Valid A) : w.pairs.card = w.distance := by
  simpa using h.flips

omit [DecidableEq T] [DecidableEq I] [DecidableEq K] in
theorem Victory.Valid.bound (h : w.Valid A) : w.distance ≤ Fintype.card I :=
  h.count ▸ card_le_univ w.pairs

omit [DecidableEq T] [DecidableEq I] [DecidableEq K] in
theorem Victory.Valid.unique (h : w.Valid A) (k : v.Valid A) : w.distance = v.distance := by
  have a := h.lower _ _ k.chosen k.terms
  have b := k.lower _ _ h.chosen h.terms
  rw [k.count] at a
  rw [h.count] at b
  exact le_antisymm a b

namespace Schedule
variable (z : Schedule T I R) (room : 2 * Fintype.card I < Fintype.card R) (alt : Alt A)
include room alt

theorem correct : Correct A (z.solve A) := by
  have c := z.concluded room alt (Fintype.card I+1)
  rw [solve,Axis.length_eq]
  cases e : z.run A (Fintype.card I+1) with
  | inl S =>
    rw [e] at c
    obtain ⟨done,ok,_⟩ := c
    have dual := ok.dual
    rw [done] at dual
    exact dual.stopped ok.table.same _
  | inr w =>
    rw [e] at c
    exact c.2

theorem captured : Captured z A (z.capture A) := by
  have c := z.correct room alt
  rw [capture]
  cases e : z.solve A with
  | none =>
    rw [e] at c
    exact c
  | some w =>
    rw [e] at c
    have sw : w.Valid A := c
    have t := z.concluded room alt w.distance
    simp only
    cases a : z.run A w.distance with
    | inl S =>
      rw [a] at t
      exact ⟨sw,t⟩
    | inr v =>
      rw [a] at t
      exact False.elim (t.1.ne (t.2.unique sw))

end Schedule
end FastLDMI.HI
