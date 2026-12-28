import GMP.Near.Tiny.Progress

/-!
# Local correctness and amortized running time
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {E : Type}

structure Legal (k : ℕ) (rev : Bool) (b : Bins.Access E) (S : Bins.Snapshot E)
    (v : Incoming E) (P : ℕ → Prop) : Prop where
  table : Built (place v).d v.2.1
  test : (place v).Tests (material k rev v) P
  read : Reads (place v) S b (payload v) (ref v)

variable {k : ℕ} {rev : Bool} {S : Bins.Snapshot E} {b : Bins.Access E}
    {v : Incoming E} {P : ℕ → Prop}

def page (k : ℕ) (rev : Bool) (v : Incoming E) : Page E := (v,openPage k rev v)

theorem Legal.progress (h : Legal k rev b S v P) (s)
    (ok : ongoing (place v) S (ref v) s) :
    Progress (place v) S (ref v) P s (act b (page k rev v,s)) :=
  inspect_progress h.read ok h.test (h.table.correct (ok.fit h.test))

theorem Legal.descends (h : Legal k rev b S v P) :
    Descends (ongoing (place v) S (ref v)) (done (place v) S (ref v) P)
      (potential (place v)) (balance (place v)) (fun s => act b (page k rev v,s)) := by
  constructor
  · intro s ok stop
    have g := h.progress s ok
    rwa [Progress,ite_eq_left stop] at g
  intro s ok more
  have g := h.progress s ok
  rwa [Progress,ite_eq_right more] at g

theorem enough (v : Incoming E) (s : ℕ) :
    potential (place v) (s,0) < allowance v := by
  change (place v).debt s+1 < 2*(place v).length + 2
  have := Site.debt_le (place v) s
  omega

theorem loop_spec (b : Bins.Access E) : ∃ C, ∀ k rev S v P s,
    Legal k rev b S v P → (place v).Local S s →
    let z := loop b (page k rev v,s,0)
    done (place v) S (ref v) P z.1 ∧
      z.2 + C*(place v).debt z.1.1 ≤ C*((place v).debt s+2) := by
  obtain ⟨C,run⟩ := retry_spec (actFormula b)
  refine ⟨C,?_⟩
  intro k rev S v P s h ok
  let n := fun x : Page E => x.2.1
  have fuel : potential (place v) (s,0) < n (page k rev v) := enough v s
  have init : ongoing (place v) S (ref v) (s,0) := ok.initial _
  have t := run n (page k rev v) (s,0) _ _ _ _ h.descends init fuel
  rw [show potential (place v) (s,0)+1 = (place v).debt s+2 by rfl] at t
  unfold loop
  exact t

end GMP.Near.Tiny
