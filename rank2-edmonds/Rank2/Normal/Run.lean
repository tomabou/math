import Rank2.Normal.Pay

/-! The simulation is proved simultaneously for output, work and peak,
by following exactly the selected zero-test branches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Normal
open Run Audit

variable {A B C : Wire} {n p m l d b w : ℕ} {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

open Code

theorem emit_ok (t : Branch n p m d) {v : Sources A d} {x : A K} {y : Fin d → K}
    (hv : Ready h v x y) :
    Meets ((emit t v).run h x) (decode (t.run h y).val)
      (budget (t.run h y).work m) (t.run h y).peak := by
  induction t generalizing A with
  | ret r =>
    rw [emit,Tree.run]
    exact (finish_ok r).weaken (by simp [budget,Run.pure]) le_rfl
  | literal c t ih =>
    rw [emit,Tree.run]
    let z : K := if c then 1 else 0
    exact (keep_meets (constant c) (ih (hv.extend z))).weaken
      (pay _ _ .add) le_rfl
  | binary o i j t ih =>
    rw [emit,Tree.run]
    exact (keep_meets (binary hv o i j) (ih (hv.extend _))).weaken
      (pay _ _ o) le_rfl
  | split i t f ht hf =>
    rw [emit,Tree.run]
    have go (r : Branch n p m _) (hr : Meets ((emit r v).run h x)
        (decode (r.run h y).val) (budget (r.run h y).work m) (r.run h y).peak)
        (hs : (if decide (y i = 0) then emit t v else emit f v) = emit r v) :
        Meets ((Code.cond (.isZero (v i)) (emit t v) (emit f v)).run h x)
          (decode (r.run h y).val) (budget (1+(r.run h y).work) m) (r.run h y).peak :=
      (cond_meets (hv.test i) (by rw [hs]; exact hr :
        Meets _ _ (budget (r.run h y).work m) (r.run h y).peak)).weaken
          (by unfold budget; omega) (by simp)
    simp only [Run.bind,Run.step,Nat.zero_max]
    revert go
    generalize decide (y i = 0) = c
    intro go
    cases c
    · exact go f (hf hv) rfl
    · exact go t (ht hv) rfl

theorem restore_ok (t : Program n p m) (h : K → ℕ) (a : Data n p m K) :
    Meets ((restore t).run h a) (execute t h a).val
      (budget (execute t h a).work m) (execute t h a).peak := by
  simpa only [restore,execute,Run.bind,Run.pure,Nat.add_zero,Nat.max_zero] using
    emit_ok t (ready h a)

end Rank2.Normal
