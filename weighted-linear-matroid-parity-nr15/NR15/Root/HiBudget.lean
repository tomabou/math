import NR15.Root.HiPadding
import NR15.Root.HiBind

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable {I : Type*} {l k : ℕ}

open NR15.Flag.Ordered.Bottom.Pass.Harbor
variable {w : Body F} {mp : Courier.Mix F}
  {a : Epoch.Change v.d w.d} {π : Aux.Table F} {Z : ℕ → Fin v.d.n → F}


theorem increase_cost (e : w.t = v.t)
    (u : w.load ≤ v.load + penalty (10*wide v.t*v.t.rows)) :
    w.credit δ k ≤ v.credit δ k + 256*Epoch.rate δ (k+1) (size v.t) := by
  rw [Body.credit,e,Body.credit]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u)
    (show 0 ≤ Epoch.unit δ k (size v.t) by unfold Epoch.unit;positivity)).trans ?_
  rw [Nat.cast_add,mul_add]
  exact add_le_add_right (credit_inc _ _) _

theorem charge_upper (p : v.Valid c) (u : Covers a mp) :
    Epoch.charge δ b (size v.t) a ≤ 13*Epoch.rate δ b (size v.t) := by
  have e := Logbook.dispose p.point (u.log.trans (congrArg _ v.dim.symm))
  rw [Epoch.charge,Epoch.rate,u.zero,card_empty,mul_zero,add_zero,mul_left_comm 13]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Epoch.unit;positivity)
  exact_mod_cast (show total (size v.t)*rank (size v.t)+a.waste (size v.t) ≤
    13*(total (size v.t)*rank (size v.t)) by rw [mul_assoc] at e;omega)

theorem storage_bound (p : v.Valid c) (h : Printed b (size v.t) a Z π) (d : 0 ≤ δ) :
    Courier.Charge (Digit.width v.x,Digit.height v.x,mp,(warehouse w.x).1.1.1.2.2.2,π)
      (Epoch.rate δ b (size v.t)) := by
  have e : Digit.width v.x ≤ total (size v.t) := by rw [←v.dim]; exact p.point.dims
  have i : Digit.height v.x ≤ rank (size v.t) := by
    have := p.point.width
    unfold dark world dep at this
    rw [v.frame] at this
    exact this
  let n := total (size v.t)
  let r := rank (size v.t)
  let f := Epoch.factor b n
  have y := (sized v.t).positive
  have l := (sized v.t).pos
  have p₀ : (↑(r*n*f) : ℝ) ≤ Epoch.rate δ b (size v.t) := by
    rw [shape_cost]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.mpr y) d)
  have g : Aux.height π * Digit.width v.x ≤ r*n*f :=
    (Nat.mul_le_mul h.height e).trans_eq (Nat.mul_right_comm ..)
  have z : Digit.height v.x * Aux.width π ≤ r*n*f :=
    (Nat.mul_le_mul i h.width).trans_eq (Nat.mul_assoc ..).symm
  have y₁ : Aux.height π ≤ r*n*f :=
    h.height.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ l))
  have z₁ : Aux.width π ≤ r*n*f :=
    h.width.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ y))
  exact ⟨(sized _).ample d b,(Nat.cast_le.mpr y₁).trans p₀,
    (Nat.cast_le.mpr e).trans (total_rate _ d _),
    (show (Aux.height π:ℝ)*Digit.width v.x ≤ ((r*n*f:ℕ):ℝ) by exact_mod_cast g).trans p₀,
    (Nat.cast_le.mpr i).trans (rank_rate _ d _),(Nat.cast_le.mpr z₁).trans p₀,
    (show (Digit.height v.x:ℝ)*Aux.width π ≤ ((r*n*f:ℕ):ℝ) by exact_mod_cast z).trans p₀⟩

end Glide
end NR15.Root.High
