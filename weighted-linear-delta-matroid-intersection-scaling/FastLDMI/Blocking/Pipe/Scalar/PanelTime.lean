import FastLDMI.Blocking.Pipe.Scalar.PanelVal

/-! The count of padded square cells is at most twice the true panel area. This prevents an extra quadratic startup charge at a small pivot. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

theorem panel_fee (v : Permit θ N q C) (d : 0 < k) (t : k ≤ N) :
    panelFee θ.wide K k + 3 ≤ 100*C*(k*k*q) := by
  have e := v.wide K d t
  have l := v.root_pos
  have p := v.charge
  have h₁ := Nat.le_mul_of_pos_right k d
  have h₂ := (Nat.le_mul_of_pos_right (k*k) l).trans
    (Nat.le_mul_of_pos_left _ p)
  simp only [panelFee,MM.loopCost,callWith,fields,sendArgs,produce,returnArgs,fetch1,pass1,store1]
  ring_nf at h₁ h₂ e ⊢
  omega

theorem panel_area (h : k ≤ m) : (m/k+1)*k ≤ 2*m := by
  have e := Nat.div_mul_le_self m k
  rw [add_mul,one_mul];omega

theorem thin_fee (v : Permit θ N q C) (d : 0 < k) (h : k ≤ m) (t : m ≤ N) :
    thinFee θ.wide K m k ≤ 300*C*(m*k*q) := by
  have e := Nat.mul_le_mul_left (m/k+1) (panel_fee (K:=K) v d (h.trans t))
  have z := Nat.mul_le_mul_right (100*C*k*q) (panel_area h)
  have y := (Nat.le_mul_of_pos_right (m*k) v.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.charge)
  have x := Nat.le_mul_of_pos_right m d
  simp only [thinFee,MM.loopCost,callWith,fields,sendArgs,produce,returnArgs,fetch1,pass1,store1,arith1]
  ring_nf at e z y x ⊢
  omega

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
