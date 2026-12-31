import Rank2.SymbolRun.Sound

/-! A pathwise bound is sufficient to satisfy all symbolic checks
made in the selected branch. -/
set_option autoImplicit false
namespace Rank2.Synth
open Audit

variable {n p m d b : ℕ} {K : Type} [Field K] [DecidableEq K] {full : Bool}
    {x : ℕ → K} {h : K → ℕ} {ok : Tm → Fml}

theorem forward_complete
    (good : ∀ s : Tm, h (s.eval x) ≤ b → (ok s).holds x)
    (t : PathTree n p m d) (v : Fin d → Tm)
    (hp : (post n p m full (t.run h (interp x v)).val).holds x)
    (hw : (t.run h (interp x v)).peak ≤ b) :
    (forward full ok t v).holds x := by
  induction t with
  | ret y => exact hp
  | literal c q ih =>
    rw [Tree.run] at hp hw
    have ha := good (symLit c) (by rw [eval_lit]; exact (le_max_left ..).trans hw)
    have hb := ih (Tree.attach (symLit c) v)
      (by rw [interp_extend,eval_lit]; exact hp)
      (by rw [interp_extend,eval_lit]; exact (le_max_right ..).trans hw)
    exact Fml.holds_and.mpr ⟨ha,hb⟩
  | binary o l r q ih =>
    rw [Tree.run] at hp hw
    let s := symOp o (v l) (v r)
    have ha := good s (by unfold s; rw [eval_op]; exact (le_max_left ..).trans hw)
    have hb := ih (Tree.attach s v)
      (by unfold s; rw [interp_extend,eval_op]; exact hp)
      (by unfold s; rw [interp_extend,eval_op]; exact (le_max_right ..).trans hw)
    exact Fml.holds_and.mpr ⟨ha,hb⟩
  | split i q r hq hr =>
    rw [Tree.run] at hp hw
    by_cases hz : interp x v i = 0
    · simp only [Run.bind,Run.step,Nat.zero_max,hz,decide_true,ite_true] at hp hw
      have hj := hq v hp hw
      rw [forward,Fml.holds_or,Fml.holds_and,Fml.holds_eq]
      exact Or.inl ⟨hz,hj⟩
    · simp only [Run.bind,Run.step,Nat.zero_max,decide_eq_true_eq,hz,ite_false] at hp hw
      have hj := hr v hp hw
      rw [forward,Fml.holds_or]
      exact Or.inr (Fml.holds_and.mpr ⟨Fml.holds_not.mpr
        (fun e => hz (Fml.holds_eq.mp e)),hj⟩)

end Rank2.Synth
