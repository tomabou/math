import Rank2.SymbolRun.Motion

/-! Soundness of symbolic execution with upper bounds on height. -/
set_option autoImplicit false
namespace Rank2.Synth
open Audit

variable {n p m d b : ℕ} {K : Type} [Field K] [DecidableEq K] {full : Bool}
    {x : ℕ → K} {h : K → ℕ} {ok : Tm → Fml}

theorem forward_sound (good : ∀ s : Tm, (ok s).holds x → h (s.eval x) ≤ b)
    (t : PathTree n p m d) (v : Fin d → Tm) (hf : (forward full ok t v).holds x) :
    (post n p m full (t.run h (interp x v)).val).holds x ∧
      (t.run h (interp x v)).peak ≤ b := by
  induction t with
  | ret y => exact ⟨hf,Nat.zero_le _⟩
  | literal c q ih =>
    obtain ⟨hl,hr⟩ := Fml.holds_and.mp hf
    have ha := good (symLit c) hl
    have hb := ih (Tree.attach (symLit c) v) hr
    rw [interp_extend,eval_lit] at hb
    rw [eval_lit] at ha
    rw [Tree.run]
    exact ⟨hb.1,max_le ha hb.2⟩
  | binary o i j q ih =>
    obtain ⟨hl,hr⟩ := Fml.holds_and.mp hf
    have ha := good (symOp o (v i) (v j)) hl
    have hb := ih (Tree.attach (symOp o (v i) (v j)) v) hr
    rw [interp_extend,eval_op] at hb
    rw [eval_op] at ha
    rw [Tree.run]
    exact ⟨hb.1,max_le ha hb.2⟩
  | split i q r hq hr =>
    rw [Tree.run]
    simp only [forward,Fml.holds_or,Fml.holds_and,Fml.holds_not,Fml.holds_eq,Tm.eval] at hf
    rcases hf with ⟨hz,hu⟩ | ⟨hz,hu⟩
    · have hv : interp x v i = 0 := hz
      simpa only [Run.bind,Run.step,Nat.zero_max,hv,decide_true,ite_true] using hq v hu
    · have hv : interp x v i ≠ 0 := hz
      simpa only [Run.bind,Run.step,Nat.zero_max,decide_eq_true_eq,hv,ite_false] using hr v hu

end Rank2.Synth
