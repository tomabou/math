import FastLDMI.Blocking.Pipe.Wide.Envelope

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Boarding Format
variable {r N n C L M G p b u v w m a q k t i j H e : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {edge : Slots} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}
namespace Blueprint
variable {y : Blueprint}

open Epoch.Schedule

theorem final (a : y.Valid C L) (h : G^40 ≤ n^7)
    (g : 0 < G) (l : G ≤ n) (r : n ≤ m^2) (t : G ≤ w^2) :
    LastRule (actual (y.setting n G).area) y.kit.kernels K (min G (p+1))
      (endFee L (y.bound C n) (64*n) (8*w)) := by
  intro A e S j v
  obtain ⟨σ,τ,ξ,η,z,b⟩ := a.global.finish
  obtain ⟨d,q⟩ := Arms.Finish.solve_ok z (actual (y.setting n G).area) e S j
  rw [(actual (y.setting n G).area).length_eq,Fintype.card_fin] at q
  have f := fit a h g l r t
  have o : (y.base n:ℝ) ≤ y.bound C n := by
    exact_mod_cast (envelope_data y.kit.depth (C+2000) (pad n)).2.1
  have i := (last_height y.kit (pad n) (64*G)).trans
    (mul_le_mul_of_nonneg_left o (by norm_num))
  rw [← y.capacity] at i
  have z' := q.trans (last_bound z i f.area (v.trans ((min_le_left ..).trans
    (t.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left w (by decide : 0 < 8)) _)))) f.active b)
  exact ⟨d,by exact_mod_cast z'⟩

/-- This lookup selects a precomputed tile family.  The height depends only
on the base already computed by the launch operation. -/
def install (y : Blueprint) (n G : ℕ) : Result (Slots × ℕ) :=
  let job := y.launch n G
  ⟨(job.value,12*y.kit.depth*job.value.base+2),
    fields 5+fields 3+callWith 3+job.cost+fields 8+3*arith1+produce 2⟩

theorem install_eq (y : Blueprint) (n G : ℕ) :
    (y.install n G).value = (y.setting n G, height y.kit n) := by
  simp only [install,launch_eq]
  rfl

def prep (y : Blueprint) (n G : ℕ) :=
  fields 3+callWith 3+(y.install n G).cost+fields 2+fields 8+fields 5+fields 3+
    produce 3+callWith 12+produce 2

end Blueprint

end
end FastLDMI.Blocking.Tree.Tier.Wide
