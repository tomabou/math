import Rank2.Reference.Find
import Rank2.Synth.Build

/-! An executable reference solver for every size, with an explicit
shape-dependent cost bound. Its determinant expansion is expensive.
In the fast family this path is used only if the meter fits. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Run Pencil

def solve (n p m : ℕ) (full : Bool) : Solver n p m :=
  (prepare n p m full).compile

def meter (n p m : ℕ) (full : Bool) := (prepare n p m full).meter

variable {n p m : ℕ} {K : Type} [Field K] [DecidableEq K]

theorem solution (full : Bool) (a : Data n p m K) (h : K → ℕ) :
    Answers full a ((solve n p m full).run h a) (meter n p m full) := by
  obtain ⟨he,hw,_⟩ := Plan.compiled (plain a) (prepare n p m full)
  obtain ⟨hr,hs⟩ := correct a full
  obtain ⟨hv,hc⟩ := Code.run_same (solve n p m full) h (fun _ => 0) a
  unfold Answers
  rw [hv,hc,show ((solve n p m full).run (fun _ => 0) a).val = _ from he]
  refine ⟨hr,hw,fun hf => ⟨(hs hf).optimal,?_,hs hf⟩⟩
  have h₁ : (Audit.decode ((prepare n p m full).eval a)).1 = rank a (Support.all m) := hr
  rw [h₁]
  exact (hs hf).optimal.witness

theorem height (full : Bool) (a : Data n p m ℚ) :
    ((solve n p m full).run bits a).peak ≤
      (inputLength a + 1)*meter n p m full + 2 :=
  (Plan.compiled (rational a) (prepare n p m full)).2.2

theorem simple (n p m : ℕ) (full : Bool) :
    Normal.Simple (2+n+p+m) (solve n p m full) :=
  (prepare n p m full).simple

end Rank2.Reference
