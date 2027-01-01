import FastLDMI.Execution.Control.WideLaunch

/-! Even on extreme admissible input lengths every observed argument to the wide launch fits in its field-independent capacity. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Tier.Wide Tier.Epoch.Schedule Format

theorem wide_run_bound (y : Blueprint) (h : 0 < n) (l : G ≤ n) :
    Within (capacity y.kit.depth (pad n)) (wideRun y n G).record := by
  obtain ⟨a,w,d,v⟩ := scale_room y.kit.pos (pad n)
  have r := y.positive
  have e : 12*y.kit.depth = 240*y.steps := by rw [y.grid_size];omega
  have u : pad n + 1 = 64*n := by unfold pad;omega
  have c := scale_pos y.kit.depth (pad n)
  have t := locate_within y.positive (by decide : 0 < 7) (by decide : 0 < 6) c
    (show 6*(7*y.steps) ≤ 12*y.kit.depth by omega) d le_rfl
    (by omega) (show 8*G ≤ capacity y.kit.depth (pad n) by omega)
  let j := (locate (scale y.kit.depth (pad n)) 6 7 y.steps G).value
  have k : j.val ≤ 7*y.steps := Nat.le_of_lt_succ j.isLt
  have z : (scale y.kit.depth (pad n))^(240*y.steps) ≤ capacity y.kit.depth (pad n) := by
    rw [← e];exact le_rfl
  have b := wide_series (y.menu j) k c (e ▸ d : 240*y.steps ≤ capacity y.kit.depth (pad n)) z
  simp only [wideRun,within_join,calibration_value]
  refine ⟨⟨⟨?_,calibration_within y.kit.pos (pad n)⟩,t⟩,b⟩
  simp [Within];omega

theorem Within.mono {l : Sheet} (h : Within b l) (m : b ≤ a) : Within a l :=
  fun z hz t ht => (h z hz t ht).trans m

theorem wide_quadratic (y : Blueprint) (h : 0 < n) (l : G ≤ n) :
    Within ((amplify y.kit.depth * (64*n))^2) (wideRun y n G).record := by
  have u : pad n + 1 = 64*n := by unfold pad;omega
  apply (wide_run_bound y h l).mono
  simpa only [ceiling,u] using capacity_quadratic y.kit.pos (pad n)

end FastLDMI.Steps.Arithmetic
