import FastLDMI.Execution.Control.Plan
import FastLDMI.Execution.Control.WideBound
import FastLDMI.Blocking.Pipe.Tier.Padding

/-! The ordinary schedule, width calls and epoch plan share a single dimension-dependent bound. Their outputs and clocks are tied to the original counted subroutines. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Tier.Epoch.Schedule Format

theorem ordinary_quadratic (E : Seed) (z : Kit) (h : 0 < n) (l : G ≤ n) :
    let p := pad n
    let x := schedule z p (64*G)
    let d := sizes z p (64*G)
    let b := (amplify z.depth * (64*n))^2
    Within b (configRun z p (64*G)).record ∧
    Within b (sizePowers x).record ∧
    Within b (planRun E x d G).record := by
  let p := pad n
  let x := schedule z p (64*G)
  let d := sizes z p (64*G)
  have e : p+1 = 64*n := by unfold p pad;omega
  obtain ⟨u,v,m,w⟩ := scale_room z.pos p
  have r : 0 < x.base := by unfold x;rw [base];exact scale_pos ..
  have s : 12*x.point.granularity ≤ capacity z.depth p := by
    unfold x;rw [precision];exact m
  have a : x.base^(12*x.point.granularity) ≤ capacity z.depth p := by
    unfold x;rw [base,precision];exact le_rfl
  have c : d.capacity ≤ capacity z.depth p := by
    unfold d;rw [Format.capacity];exact le_rfl
  have b : capacity z.depth p ≤ (amplify z.depth * (64*n))^2 := by
    simpa only [ceiling,e] using capacity_quadratic z.pos p
  exact ⟨(config_within z p (64*G) (by omega)).mono b,(width_series x r s a).mono b,
    (plan_within E x d (balanced ..) c (by omega) (by omega) r s a).mono b⟩

end FastLDMI.Steps.Arithmetic
