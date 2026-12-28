import GMP.Time.Search.Bounds

/-!
# The live invariant at the stopping prefix

Even if an upper dispatcher returns in the middle of its scan, the
state satisfies the upper phase invariant. The entry and exit states
of the loop are covered without an extra reconstruction pass.
-/

namespace GMP.Search.Ordered.Rounds.Realization

open UMP.HI

variable {Q X Y V S : Type} {E : Rounds Q X Y V}
  {m : Model S V} {P : S → Prop} (R : Realization E m P)
  {k : ℕ} {q : Q}

def InPhase (q : Q) := ∃ j, R.before j q ∨ R.lower j q ∨ R.upper j q

theorem after_round (ok : R.before k q) (r : m.Ready P k (R.view q)) :
    R.InPhase (E.round ((k,m.width,m.inputs),q)).1.1 := by
  have low := (R.lowerStep_spec ok r).2
  cases hit : (E.lowerStep m k q).1.2.1 with
  | true =>
    rw [E.return_eq m hit]
    exact ⟨k,.inr (.inl low)⟩
  | false =>
    rw [E.continue_eq m hit]
    exact ⟨k,.inr (.inr (R.upperStep_spec low (R.grown ok r hit)).2)⟩

theorem after_segment (len : ℕ) (tag : HitMark V) (ok : R.before k q)
    (r : m.Ready P k (R.view q)) : R.InPhase (E.segment m k len q tag).1.1 := by
  induction len generalizing k q tag with
  | zero => exact ⟨k,.inl ok⟩
  | succ len ih =>
    cases hit : (E.round ((k,m.width,m.inputs),q)).1.2.1 with
    | true =>
      rw [E.segment_hit m k len q tag hit]
      exact R.after_round ok r
    | false =>
      obtain ⟨valid,ready⟩ := (R.round_spec ok r).2 hit
      rw [E.segment_next m k len q tag hit]
      exact ih _ valid ready

theorem after_run (len : ℕ) (ok : R.before 0 q) (r : m.Ready P 0 (R.view q)) :
    R.InPhase (E.run (len,(m.width,m.inputs),q)).1.1 :=
  R.after_segment len E.lower.miss ok r

end GMP.Search.Ordered.Rounds.Realization

namespace GMP.Search.Ordered.Input

open UMP UMP.HI UMP.HI.Reverse

variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ} {A : PairMatrix F n m}
    {s : UMP.Selection m} {Q X Y : Type} {E : Rounds Q X Y ℕ} {read : ℕ → Node n m}
    {R : (E.lift read).Realization (machine A s) (valid A s)} {q : Q}

theorem output_live (len : ℕ) (ok : R.before 0 q) (start : R.view q = initial A s) :
    R.InPhase (E.run (len,dimensions A s,q)).1.1 := by
  have r : (machine A s).Ready (valid A s) 0 (R.view q) := start.symm ▸ initial_ready A s
  have live := R.after_run len ok r
  rw [E.lift_run] at live
  exact live

theorem observe_state (z : Marked Q ℕ) :
    (observeRun R z).state = R.view z.1 := by
  simp only [observeRun,Device.decode]
  split <;> rfl

end GMP.Search.Ordered.Input

