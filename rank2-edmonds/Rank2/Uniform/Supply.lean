import Rank2.Uniform.Choice
import Rank2.Abstract.Universal
import Rank2.SymbolRun.Sample

/-! The depth bound and polynomial symbolic height imply a common
constant. The generator only uses this lemma to justify termination. -/
set_option autoImplicit false
namespace Rank2.Synth
open BudgetInt

theorem covered_of (s : ℕ)
    (hv : ∀ {n p m b : ℕ} {full : Bool} {t : Candidate n p m},
      Compatible full t b → Approved full t b) : Covered s := by
  obtain ⟨D,P,hD,H⟩ := universal (half_pos (slack_pos s))
  obtain ⟨c,d,hp⟩ := polynomial P
  obtain ⟨k,hk⟩ := exists_nat_gt D
  let C := k+c+d
  have hC : 0 < C := by
    have : 0 < k := by exact_mod_cast hD.trans hk
    unfold C;omega
  have hd : D ≤ ((tune s C).scale:ℝ) := by
    apply hk.le.trans
    exact_mod_cast (show k ≤ C by unfold C;omega)
  refine ⟨C,hC,fun n p m full => ?_⟩
  obtain ⟨q,w,hq,hw⟩ := H n p m full
  have hw' : w ≤ (tune s C).work n p m full := by
    exact_mod_cast hw.trans ((tune_window s C).work hD hd n p m full).1
  have hn : 1 ≤ extent n p m := by unfold extent;omega
  have hb : P.eval (extent n p m) ≤ (tune s C).limit n p m :=
    (hp _ hn).trans (Nat.mul_le_mul (show c ≤ C by unfold C;omega)
      (Nat.pow_le_pow_right hn (show d ≤ C by unfold C;omega)))
  refine succeeds ((sample_depth q w).trans hw') (hv ?_)
  apply sample_ok
  intro K _ _ a g ha
  obtain ⟨hx,hy,hz,ho⟩ := hq K a g ha
  exact ⟨hx,hy,hz.trans hb,ho⟩

end Rank2.Synth
