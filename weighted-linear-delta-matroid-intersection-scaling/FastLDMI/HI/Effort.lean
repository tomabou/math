import FastLDMI.HI.Attempts

/-!
# The two amortized terms

Every changed support mask belongs to a newly labelled vertex. A
short scan, the last attempted row, and the per-action setup are
linear in the padded dimension. The two variable terms below account
for the earlier rows of the scan and the writes of entire masks.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    {B C : Board T I R K} {d : ℕ} {x y : V T I R} {f : V T I R → V T I R}
    {X Y : Finset (V T I R)} {S U : Session T I R K} {q : Option (Choice T I R)}
    {m : Move T I R K}

def size (T I R : Type) [Fintype T] [Fintype I] [Fintype R] := Fintype.card (V T I R) + 1

namespace size
omit [DecidableEq T] [DecidableEq I] [DecidableEq R]
theorem pos : 0 < size T I R := Nat.succ_pos _
theorem support : Fintype.card (V T I R) < size T I R := Nat.lt_succ_self _
theorem real : Fintype.card I < size T I R := by simp [size,V,Axes,Fintype.card_sum]; omega
theorem reserve : Fintype.card R < size T I R := by simp [size,V,Axes,Fintype.card_sum]; omega
end size

namespace Session

def untilRow (S : Session T I R K) : Option (Choice T I R) → ℕ
  | none => Fintype.card (V T I R)
  | some (u,_) => S.board.rank u

def growth (S : Session T I R K) : Move T I R K → ℕ
  | inl U => U.board.assigned.card - S.board.assigned.card
  | inr _ => 0

def effort (S : Session T I R K) (q : Option (Choice T I R)) (m : Move T I R K) :=
  size T I R + S.board.costPrefix S.round S.cursor (S.untilRow q) +
    size T I R * S.growth m

def spent (S : Session T I R K) :=
  S.board.spent S.round S.cursor + size T I R * S.board.assigned.card

theorem ceiling (S : Session T I R K) (q : Option (Choice T I R)) (m : Move T I R K) :
    S.spent + S.effort q m ≤ 4 * size T I R ^ 2 := by
  have bound := S.board.limit S.round S.cursor (S.untilRow q)
  have left : S.board.spent S.round S.cursor +
      S.board.costPrefix S.round S.cursor (S.untilRow q) ≤ size T I R * (size T I R + size T I R) :=
    bound.trans (Nat.mul_le_mul size.support.le (Nat.add_le_add size.support.le size.real.le))
  have right : S.board.assigned.card + S.growth m ≤ size T I R := by
    have a : S.board.assigned.card ≤ size T I R := (card_le_univ _).trans size.support.le
    cases m with
    | inr => simpa [growth]
    | inl U =>
      have b : U.board.assigned.card ≤ size T I R := (card_le_univ _).trans size.support.le
      rw [growth]; omega
  have r := Nat.mul_le_mul_left (size T I R) right
  have p : size T I R ≤ size T I R * size T I R :=
    Nat.le_mul_of_pos_right _ size.pos
  rw [mul_add] at left r
  rw [spent,effort,pow_two]
  omega

end Session

variable [Field K]

theorem Layout.count (h : Layout B C d X Y x y f) :
    C.assigned.card - B.assigned.card = X.card + Y.card := by
  rw [h.assigned,card_union_of_disjoint (disjoint_union_left.mpr ⟨h.oldY,h.sep⟩),
    card_union_of_disjoint h.oldX]
  omega

variable {z : Schedule T I R} {A : Mat (Axes T I) K}

theorem Action.increase (a : Action z A S q (inl U)) :
    S.spent + S.effort q (inl U) ≤ U.spent + size T I R := by
  have parts : S.board.spent S.round S.cursor +
      S.board.costPrefix S.round S.cursor (S.untilRow q) ≤ U.board.spent U.round U.cursor ∧
      S.board.assigned.card ≤ U.board.assigned.card := by
    cases a with
    | clock => exact ⟨S.board.pass_clock ..,le_rfl⟩
    | publish step act win alloc =>
      have adv := step.advance
      exact ⟨adv.pass_event (adv.old.live act.row) win.1,card_le_card adv.includeLabels⟩
  have e := congrArg (size T I R * ·) (Nat.add_sub_of_le parts.2)
  simp only [mul_add] at e
  simp only [Session.spent,Session.effort,Session.growth]
  omega

end FastLDMI.HI
