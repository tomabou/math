import GMP.Time.Search.Refinement

/-!
# Agreement at every stopping prefix

A phase may request a prefix and inspect a miss state, or stop sooner
on the first hit. Equality here is equality of the complete HI result,
not only equality of the answer's cardinality.
-/

namespace GMP.Search.Ordered.Rounds

open UMP.HI

variable {Q X Y V S : Type} (E : Rounds Q X Y V) (m : Model S V)

def segment (k n : ℕ) (q : Q) (tag : HitMark V) : Cost.Run (Marked Q V) :=
  let z := Cost.untilFrom (fun i s => E.body (i,s)) n k ((m.width,m.inputs),q,tag)
  (z.1.2,z.2)

theorem segment_zero (k : ℕ) (q : Q) (tag : HitMark V) :
    E.segment m k 0 q tag = ((q,tag),1) := rfl

theorem segment_hit (k n : ℕ) (q : Q) (tag : HitMark V)
    (hit : (E.round ((k,m.width,m.inputs),q)).1.2.1 = true) :
    let z := E.round ((k,m.width,m.inputs),q)
    E.segment m k (n+1) q tag = (z.1,z.2+2) := by
  simp only [segment,Cost.untilFrom,body,hit,ite_true]

theorem segment_next (k n : ℕ) (q : Q) (tag : HitMark V)
    (done : (E.round ((k,m.width,m.inputs),q)).1.2.1 = false) :
    let z := E.round ((k,m.width,m.inputs),q)
    let t := E.segment m (k+1) n z.1.1 z.1.2
    E.segment m k (n+1) q tag = (t.1,z.2+3+t.2) := by
  simp only [segment,Cost.untilFrom,body,done,Bool.false_eq_true,ite_false]

theorem sweep_shift (k n : ℕ) (s : S) :
    sweep (fun i => m.round (k+i)) (n+1) s =
      (m.round k s).next (sweep (fun i => m.round (k+1+i)) n) := by
  rw [sweep_cons,Nat.add_zero]
  have eq : (fun i => m.round (k+(i+1))) = (fun i => m.round (k+1+i)) := by
    funext i
    rw [show k+(i+1) = k+1+i by omega]
  rw [eq]

namespace Realization

variable {E m} {P : S → Prop} (R : Realization E m P)

theorem segment_spec (k n : ℕ) (q : Q) (tag : HitMark V)
    (ok : R.before k q) (r : m.Ready P k (R.view q)) (cold : tag.1 = false) :
    observe R.view (Device.decode (E.segment m k n q tag).1) =
      sweep (fun i => m.round (k+i)) n (R.view q) := by
  induction n generalizing k q tag with
  | zero => simp [segment_zero,Device.decode,cold,observe,sweep]
  | succ n ih =>
    obtain ⟨same,next⟩ := R.round_spec ok r
    rw [sweep_shift,← same]
    cases hit : (E.round ((k,m.width,m.inputs),q)).1.2.1 with
    | true =>
      rw [E.segment_hit m k n q tag hit]
      simp only [Device.decode,hit,ite_true,observe,Result.next]
    | false =>
      rw [E.segment_next m k n q tag hit]
      have tail := ih (k+1) _ _ (next hit).1 (next hit).2 hit
      have done : Device.decode (E.round ((k,m.width,m.inputs),q)).1 =
          .done (E.round ((k,m.width,m.inputs),q)).1.1 := by simp [Device.decode,hit]
      rw [done]
      exact tail

/-- The sparse evaluator preserves every ordered discovery, label and
block update recorded in the exit state. -/
theorem run_spec (n : ℕ) {q : Q} (ok : R.before 0 q) (r : m.Ready P 0 (R.view q)) :
    observe R.view (Device.decode (E.run (n,(m.width,m.inputs),q)).1) =
      m.rounds n (R.view q) := by
  have a := R.segment_spec 0 n q E.lower.miss ok r rfl
  simp only [Nat.zero_add] at a
  exact a

end Realization
end GMP.Search.Ordered.Rounds
