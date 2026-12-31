import Rank2.Abstract.Search
import Rank2.Forest.Verified

/-! A single choice before the field, data and height gauge. All stage
assumptions are discharged by the certified search implementations. -/
set_option autoImplicit false
namespace Rank2.Synth
open Pencil Assembly Polynomial

theorem universal {ε : ℝ} (he : 0 < ε) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
      ∃ (q : Solver n p m) (w : ℕ),
        (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (g : Gauge K),
          InputBound g 1 a → Ranked full a (q.run (height g) a) w (P.eval (extent n p m))) ∧
        (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε)+(width m:ℝ)^(exponent full ε)) := by
  have h := prime_transfers (fun _ h => Prime.speed_all h)
  have hw : ∀ δ : ℝ, 0 < δ → Stage.Warm δ := fun _ hδ => Meso.warm hδ (h.small _ hδ)
  have ht := hw _ (by norm_num : (0:ℝ) < 1/2)
  have hδ := half_pos he
  have hM := Meso.middle hδ (h.small _ hδ) (h.medium _ (half_pos hδ))
  have hL := pivotLocal hδ (fun _ h' => Local.Improve.speed h' h.stationary ht)
  have hS := Stage.main (first_stage ht hδ.le) hL hM
  have hfinal := universal_of_search hδ hS (hw _ hδ)
  rwa [show ε/2+ε/2 = ε by ring] at hfinal

end Rank2.Synth
