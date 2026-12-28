import GMP.Time.Search.Names
import UMP.HIHitPrefix

/-!
# Charging the rounds actually executed

The last-layer procedure is called with a bound given by the number
of vertices. A successful call must only pay through the date of the
first hit. The same early-return flag controls the executed steps,
the reported day and the cost bound.
-/

namespace GMP.Search.Ordered

open UMP.HI

def elapsed {V : Type} (limit : ℕ) (tag : HitMark V) :=
  if tag.1 then tag.2.1 + 1 else limit

namespace Rounds

variable {Q X Y V S : Type} {E : Rounds Q X Y V}
  {m : Model S V} {P : S → Prop} {R : Realization E m P}
  {credit : Q → ℕ} {allow k : ℕ} {q : Q}

theorem Realization.tag (ok : R.before k q) (r : m.Ready P k (R.view q))
    (hit : (E.round ((k,m.width,m.inputs),q)).1.2.1 = true) :
    (E.round ((k,m.width,m.inputs),q)).1.2.2.1 = k := by
  have h := m.round_tag k (R.view q)
  rw [← (R.round_spec ok r).1] at h
  simp only [Device.decode,hit,ite_true,observe,Ensures] at h
  exact h

theorem Prices.span (p : Prices R credit allow) (len : ℕ) (tag : HitMark V)
    (ok : R.before k q) (r : m.Ready P k (R.view q)) (cold : tag.1 = false) :
    let z := E.segment m k len q tag
    z.2 + credit z.1.1 + k*(4*allow+27) ≤
      credit q + 1 + elapsed (k+len) z.1.2 * (4*allow+27) := by
  induction len generalizing k q tag with
  | zero => simp [segment_zero,elapsed,cold,Nat.add_comm]
  | succ len ih =>
    have bill := p.round_bound ok r
    dsimp only at bill
    cases hit : (E.round ((k,m.width,m.inputs),q)).1.2.1 with
    | true =>
      rw [E.segment_hit m k len q tag hit]
      simp only [elapsed,hit,ite_true,R.tag ok r hit,Nat.succ_mul]
      omega
    | false =>
      obtain ⟨valid,ready⟩ := (R.round_spec ok r).2 hit
      have rest := ih (E.round ((k,m.width,m.inputs),q)).1.2 valid ready hit
      rw [E.segment_next m k len q tag hit]
      dsimp only at rest ⊢
      rw [Nat.succ_mul,show k+1+len = k+(len+1) by omega] at rest
      omega

theorem Prices.run_cost (p : Prices R credit allow) (len : ℕ) (ok : R.before 0 q)
    (r : m.Ready P 0 (R.view q)) :
    let z := E.run (len,(m.width,m.inputs),q)
    z.2 ≤ credit q + 1 + elapsed len z.1.2 * (4*allow+27) := by
  have h := p.span len E.lower.miss ok r rfl
  simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

end Rounds

namespace Input

open UMP UMP.HI.Reverse

variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ} {A : PairMatrix F n m}
    {s : UMP.Selection m} {Q X Y : Type} {E : Rounds Q X Y ℕ} {read : ℕ → Node n m}
    {R : (E.lift read).Realization (machine A s) (valid A s)}
    {credit : Q → ℕ} {allow : ℕ} {q : Q}

theorem measured_span (legal : E.Checked F) (prices : Rounds.Prices R credit allow)
    (hs : Independent A s) (ok : R.before 0 q) (start : R.view q = initial A s) (k : ℕ) :
    let z := (E.routine F legal).run (k,dimensions A s,q)
    observeRun R z.1 = (execute A s (2*m+n) k).1 ∧
      z.2 ≤ credit q + 1 + elapsed k z.1.2 * (4*allow+27) := by
  have r : (machine A s).Ready (valid A s) 0 (R.view q) := start.symm ▸ initial_ready A s
  have h := R.run_spec k ok r
  have t := prices.run_cost k ok r
  rw [E.lift_run,start,rounds_eq hs] at h
  rw [E.lift_run] at t
  exact ⟨h,t⟩

end Input
end GMP.Search.Ordered

