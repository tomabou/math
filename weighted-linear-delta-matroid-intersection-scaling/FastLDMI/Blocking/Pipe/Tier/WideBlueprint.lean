import FastLDMI.Blocking.Pipe.Tier.WideScale

/-! Selection of the entries of a finite rectangular grid.  All tables, including their rounding bases, are selected before the field and the input. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

structure Blueprint where
  steps : ℕ
  positive : 0 < steps
  kit : Kit
  grid_size : kit.depth = 20*steps
  menu : Menu steps

namespace Blueprint

variable {y : Blueprint}

structure Valid (y : Blueprint) (C L : ℕ) : Prop where
  global : y.kit.Valid C L
  localTiles : MenuOK y.menu C

theorem exists_valid (p : 0 < r) : ∃ y C L, y.steps = r ∧ Valid y C L := by
  obtain ⟨z,t,u,c,j⟩ := Format.valid_exists (show 0 < 20*r by omega)
  obtain ⟨m,C,h⟩ := menu_exists p
  exact ⟨⟨r,p,z,c,m⟩,max t C,u,rfl,Epoch.Schedule.enlarge j (le_max_left ..),
    fun i => (h i).up (le_max_right ..)⟩

def base (y : Blueprint) (n : ℕ) := scale y.kit.depth (Epoch.Schedule.pad n)
def key (y : Blueprint) (n G : ℕ) := MM.Bank.seek (7*y.steps) (8*G) 1 (y.base n ^ 6)

def setting (y : Blueprint) (n G : ℕ) :=
  let j := (y.key n G).value
  grid (y.menu j) (y.base n) y.steps j.val

theorem base_pos (y : Blueprint) (n : ℕ) : 0 < y.base n := scale_pos ..

theorem capacity (y : Blueprint) (n G : ℕ) :
    (y.setting n G).area.capacity = (sizes y.kit (Epoch.Schedule.pad n) (64*G)).capacity := by
  rw [Format.capacity,y.grid_size]
  simp only [setting,grid,base,y.grid_size,show 12*(20*y.steps) = 240*y.steps by omega]

theorem raised (y : Blueprint) (n : ℕ) :
    2^18*n ≤ (y.base n)^(240*y.steps) := by
  let p := Epoch.Schedule.pad n
  let r := y.kit.depth
  have q : 18 ≤ 12*r := by unfold r;rw [y.grid_size];have := y.positive;omega
  have c : 0 < Format.target r p := by unfold Format.target;positivity
  obtain ⟨a,l,u⟩ := Curve.coarse_final (show 0 < 12*r by omega) c
  have h := (target_low (show 0 < r by omega) p).1.trans l
  have m : n ≤ (nextBase r p).value^(12*r) := by
    refine le_trans ?_ h
    unfold p Epoch.Schedule.pad
    omega
  have f : 240*y.steps = 12*r := by unfold r;rw [y.grid_size];omega
  rw [f]
  simp only [base,Format.scale,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q) m

theorem enough (y : Blueprint) (t : G^40 ≤ n^7) :
    8*G ≤ 1*(y.base n ^ 6)^(7*y.steps) := by
  apply (Nat.pow_le_pow_iff_left (n:=40) (by decide)).mp
  rw [one_mul,←pow_mul,←pow_mul,show 6*(7*y.steps*40) = 240*y.steps*7 by omega,pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (y.raised n) 7)
  rw [mul_pow,mul_pow]
  exact Nat.mul_le_mul (by decide) t

end Blueprint

end Wide

end
end FastLDMI.Blocking.Tree.Tier
