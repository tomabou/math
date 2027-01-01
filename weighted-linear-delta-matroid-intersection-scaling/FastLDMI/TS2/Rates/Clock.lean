import FastLDMI.TS2.Rates.Account

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

theorem cap_cover (N a : ℕ) : cap N a ≤ (stretch N*quarter (a+1))^4 := by
  rw [cap_eq,mul_pow]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (quarter_cover _)

theorem Account.panel (u : Account q N h C L) (s : a ≤ 12*N) (c : ℕ) :
    (TimeSplit.fee q.menu δ (cap N a)+128)*(2*cap N a)*(stretch N*quarter (a+1)) ≤
    L*span a c := by
  have e := (u.matrix _ (cap_high u.pos s)).2
  calc
    _ ≤ (C+128)*(2*cap N a)*(stretch N*(2*root (a+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add_right e _))
        (Nat.mul_le_mul_left _ (quarter_le _))
    _ = 4*(C+128)*stretch N^2*((a+1)*root (a+1)) := by rw [cap_eq];ring
    _ ≤ _ := Nat.mul_le_mul u.clock (space a c)

theorem Account.wave (u : Account q N h C L) (s : a ≤ 12*N) (c : ℕ)
    (K : Type) [Field K] :
    Clock.Budget q.kernels.menu K a (cap N a) (L*span a c) := by
  have z := cap_low N a
  obtain v := u.panel s c
  refine ⟨q.fleet.sound,(dim a c).trans (u.paid a c),?_,?_⟩
  · intro b r x y
    refine (TimeSplit.wide q.valid.menu q.fleet.sign K (show 0 < cap N a by omega)
      (show a ≤ cap N a by omega) x y (cap_cover N a)).trans ?_
    apply le_trans _ (Nat.mul_le_mul_right _ v)
    rw [add_comm b r,←mul_assoc,mul_right_comm _ (r+b+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.le_add_right ..) (by omega)))
  intro b r x y w
  refine (TimeSplit.panel_cost q.valid.menu q.fleet.sign K b a w y
    (y.trans (cap_cover N a))).trans ?_
  apply le_trans _ (Nat.mul_le_mul_right _ v)
  rw [mul_right_comm _ (b+r),mul_right_comm _ (b+r)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    (Nat.le_succ _)

end Rates
end
end FastLDMI.TS2
