import FastLDMI.Blocking.Pipe.Tier.WideLaunch

/-! Every block size on the grid uses the same matrix kernels.  Full, quarter-power and diagonal prices are derived simultaneously. -/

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

open MM.Schur in
theorem interior (h : Power.Rates θ r C) (p : 0 < b) (pos : 0 < N) (w : N ≤ b^(12*r))
    (e : q*q = N) : Permit θ N q (C*b) := by
  obtain ⟨σ,τ,ξ,η,v,u,y,z⟩ := h.bounds
  have l := rho_small h.grid
  have c : (C:ℝ) ≤ ((C*b:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right C p
  have a : MM.Schur.Good θ.wide := v.schur.good
  refine ⟨pos,e,Nat.mul_pos h.price p,a,v.menu.good,?_,?_,?_⟩
  · intro K inst m g t
    have j := v.wide.work_bound K g (le_refl m) (le_refl m) (le_refl m)
    have y := j.trans (mul_le_mul (u.trans c) (pay_square g (t.trans e.ge) l)
      (by positivity) (by positivity))
    exact_mod_cast y
  · intro K inst dec m g t A
    obtain ⟨o,k,f,_,s⟩ := eliminate_total a A
    unfold eliminateTask at f
    rw [f];simp only
    refine s.trans ?_
    have j := v.schur.bound K m m
    rw [max_self] at j
    have z₁ := j.trans (mul_le_mul_of_nonneg_left
      (pay_eliminate g (t.trans e.ge) v.positive l) v.schur.pos.le)
    rw [←mul_assoc] at z₁
    have z₂ := z₁.trans (mul_le_mul_of_nonneg_right (y.trans c) (by positivity))
    exact_mod_cast z₂
  intro K inst m k g t a
  have y := v.menu.bound K (by omega : 0 < 2*m) (by omega : m ≤ 2*m)
    (by omega : m ≤ 2*m) a
  have z₁ := y.trans (mul_le_mul_of_nonneg_left
    (pay_budget (t.trans e.ge) g l (pay_scale h.grid (t.trans w)) k) v.menu.pos.le)
  rw [←mul_assoc,←mul_assoc] at z₁
  have z₂ := z₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg b)) (by positivity))
  exact_mod_cast z₂



structure Budget (z : Slots) (θ : MM.Kernels) (C : ℕ) : Prop where
  royalties : z.Licensed C
  outer : Permit θ z.area.capacity z.root C
  inner : Permit θ z.area.side z.panel C
  quick : Sharp θ z.area.capacity z.fourth C

namespace Blueprint
variable {y : Blueprint}

def price (y : Blueprint) (C n : ℕ) := (C+2000)*y.base n

theorem wallet (v : y.Valid C L) (n G : ℕ) :
    Budget (y.setting n G) y.kit.kernels (y.price C n) := by
  let j := (y.key n G).value
  have h := Nat.le_of_lt_succ j.isLt
  have a := licensed (y.base_pos n) h (v.localTiles j)
  let z := y.setting n G
  change z.Licensed (y.price C n) at a
  have e : z.area.capacity = (y.base n)^(12*y.kit.depth) :=
    (y.capacity n G).trans (Format.capacity ..)
  have p := y.base_pos n
  have u : 0 < z.area.side := pow_pos p _
  have q : z.area.side ≤ z.area.capacity :=
    Nat.pow_le_pow_right p (Nat.sub_le ..)
  have g := (Epoch.Schedule.enlarge v.global (Nat.le_add_right C 2000)).rates.core
  refine ⟨a,g.permit p e a.depth,interior g p u (q.trans e.le) a.side,
    sharp (a:=z.fourth) g p e.le ?_ (pow_pos p _)⟩
  rw [←a.depth,←a.small]
  exact le_of_eq (by ring)

end Blueprint

end Wide

end
end FastLDMI.Blocking.Tree.Tier
