import FastLDMI.Blocking.Pipe.Wide.Arithmetic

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

def constant (y : Blueprint) (C L : ℕ) (ε : ℝ) :=
  Epoch.Schedule.constant y.kit.depth (C+2000) (L+10^33) ε

open Epoch.Schedule

theorem total (a : y.Valid C L) (h : G^40 ≤ n^7)
    (g : 0 < G) (l : G ≤ n) (r : n ≤ m^2) (t : G ≤ w^2)
    (z : 0 < ε) (v : suitable ε y.kit.depth) (i₀ : i ≤ G) (q : j ≤ 2*i+10*u) :
    y.prep n G + (2000*((y.setting n G).area.capacity+1)^2 +
      executionFee (y.setting n G) (y.price C n) (height y.kit n)
        (endFee L (y.bound C n) (64*n) (8*w)) j) ≤
    budget (fee (y.constant C L ε) ε n) n m w u := by
  have f := fit a h g l r t
  have b := natural_price (wallet a n G).royalties.toCapacity
    (y.balance n G) f (i₀.trans ((Nat.le_mul_of_pos_left G (by decide : 0 < 8)).trans
      (y.hits g h).1)) q (y.prep_price C n G) L
  have j₀ := coefficient (L:=L+10^33) (C:=C+2000) v
    (Epoch.Schedule.padded (show 0+1 ≤ n by omega) g).2.1.le
  exact b.trans ((Nat.mul_le_mul_right _ j₀).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4000000)).trans
    (Epoch.Schedule.absorb _ _ _ z (g.trans_le l) _ _ _)))

theorem fine_from (h : 0 < ε) (f : suitable ε r) (e : y.steps = r) :
    suitable ε y.kit.depth := by
  refine ⟨y.kit.pos,f.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ h.le
  rw [y.grid_size,e]
  exact_mod_cast (show 12*r-1 ≤ 12*(20*r)-1 by omega)

end Blueprint

end
end FastLDMI.Blocking.Tree.Tier.Wide
