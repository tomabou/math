import NR15.Flag.Landing

/-! Each stationary exchange induces a genuine prefix of the weighted
problem. A capped motion either spends its entire time window or
reduces the number of pending objects, even if a shortest search
decides that no consumption remains. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Ordinary NR53.Snapshot
open Consent Finset Tail
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {n h b M : ℕ}
  {G : Locations t.rows (Consent.tree t s).1 (Forest.count (Consent.tree t s)+1)}
  {f : Fin (Forest.count (Consent.tree t s)+1) → ℕ}

local notation "A" => t.array.matrix
local notation "U" => t.read s
local notation "S" => Snapshot.live (t.read s)
local notation "D" => Snapshot.dual (t.read s)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read s))

theorem State.trace (q : State t s n) (d : 0 < δ) (a : 0 < (S).card) (all : Bool) :
    Prefix A t.charge U (t.read (finish d t s all)) Counts.zero := by
  have c : Action A t.charge U (t.read (pivot d t s all)) Counts.zero :=
    .tie (q.pass d a all).changes
  exact ((Prefix.start q.prepared.valid).more c).more
    (Prune.action (Prune.after (q.pass d a all) q.prepared))

theorem Trimmed.contract (q : Trimmed t s n) (a : 0 < (S).card)
    (d : 0 < δ) (k : hit d t s false = true) (h : ℕ) :
    Debit A t.charge h 0 0 U (t.read (finish d t s false)) Counts.zero (block t s h) := by
  apply Debit.step (δ:=0) (q.trace d a false) a (q.pending a) (by simp)
  apply Progress.contracted
  exact Nat.add_lt_add_of_le_of_lt (vertices d false) (fewer d k)

variable (d : 0 < δ) (a : Sites t s G f) (z : scarce t s = false)
local notation "V" => t.read (goal t s M)
local notation "Y" => t.read (finish d t (goal t s M) false)

include a z in
theorem short_stop (q : State t (goal t s M) n) :
    Motion.horizon (plan t s M) = M ∨ pending Y < pending U := by
  have e := a.working.nonempty
  have e' : 0 < (V).live.card := e
  have m := a.shift (M:=M) z
  have g := (vertices (t:=t) (s:=goal t s M) d false).trans m.small
  have l : (Y).live.card ≤ (S).card := card_le_card (q.down d e' false)
  rcases a.stop (M:=M) z with k|k|⟨J,K,o,u⟩
  · exact .inl k
  · exact .inr (Nat.add_lt_add_of_lt_of_le ((vertices d false).trans_lt k) l)
  right
  by_cases v : hit d t (goal t s M) false = true
  · exact Nat.add_lt_add_of_le_of_lt g (fewer d v)
  have y : K = S := q.idle d e' (Bool.eq_false_iff.mpr v) J K o
  simp [y] at u

include a z in
theorem short_debit (q : State t (goal t s M) n)
    (h : ℕ) (cut : cap h (S).card ≤ M) :
    ∃ C, Debit A t.charge h 0 0 U Y C (block t s h) ∧ C.special = 0 := by
  have e := a.working.nonempty
  have e' : 0 < (V).live.card := e
  have m := a.shift (M:=M) z
  have w := (Prefix.start a.working.ready.valid).more m.action
  have k := Tail.chain w (q.trace d e' false)
  refine ⟨_,Debit.step (δ:=Motion.horizon (plan t s M)) k e ?_ ?_ ?_,rfl⟩
  · exact Prune.pending a.working.ready.toPrepared a.working.ready.simple e
  · simp [Counts.zero,Counts.append,shiftCount]
  rcases short_stop d a z q with u|u
  · have g := (vertices (t:=t) (s:=goal t s M) d false).trans m.small
    exact .capped (Nat.add_le_add g (card_le_card (q.down d e' false))) (cut.trans_eq u.symm)
  exact .contracted u

end NR15.Flag.Station

