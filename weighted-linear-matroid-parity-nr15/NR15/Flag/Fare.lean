import NR15.Flag.Lift
import NR53.MassMeterFlow

/-! Explicit scale choices for a short move, including area and
cumulative output scans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Motion
open NR53 NR53.Branched NR53.Front NR53.Held.Online.Flex.Mass
variable {F : Type} [Field F] [DecidableEq F] {r p e : ℕ}
  {A : Mat F r p} {c : Fin p → ℤ} {x : Task F} {s b : ℕ} {δ : ℝ}

def height (x : Task F) := Digit.height (frame x)
def axes (x : Task F) := Digit.width (frame x)
def top (x : Task F) (s : ℕ) := 20*(height x+1)+size x+s*s
def span (x : Task F) (s : ℕ) := 20*(axes x+1)+size x+s*s
def bill (δ : ℝ) (x : Task F) (s : ℕ) :=
  (((s*s:ℕ):ℝ)^δ) * ((portions (top x s) s (2*horizon x)*
    (top x s*span x s)*(logFactor (span x s))^3:ℕ):ℝ)

theorem cost_area (x : Task F) (d : 0 < δ) (h : 0 < s) :
    ((axes x:ℝ)+1)*((size x:ℝ)+height x+1) ≤ bill δ x s := by
  have a : axes x+1 ≤ span x s := by unfold span;omega
  have b : size x+height x+1 ≤ top x s := by unfold top;omega
  have c := h.trans_le (portions_board (top x s) s (2*horizon x))
  have l := pow_pos (show 0 < logFactor (span x s) from logFactor_pos _) 3
  have e := ((Nat.mul_le_mul a b).trans (mul_comm ..).le).trans
    ((Nat.le_mul_of_pos_left _ c).trans (Nat.le_mul_of_pos_right _ l))
  apply le_trans _ (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (by exact_mod_cast Nat.mul_pos h h) d.le))
  exact_mod_cast e

theorem unit (x : Task F) (d : 0 < δ) (h : 0 < s) : 1 ≤ bill δ x s := by
  refine le_trans ?_ (cost_area x d h)
  exact one_le_mul_of_one_le_of_one_le (by simp) (by linarith only [Nat.cast_nonneg (α:=ℝ) (size x),Nat.cast_nonneg (α:=ℝ) (height x)])

theorem charge_area (x : Task F) (d : 0 < δ) (h : 0 < s) :
    area x ≤ bill δ x s := by
  apply le_trans _ (cost_area x d h)
  exact mul_le_mul (show (axes x:ℝ) ≤ axes x+1 by simp)
    (by gcongr; exact le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

theorem charge_axes (x : Task F) (d : 0 < δ) (h : 0 < s) :
    (axes x:ℝ) ≤ bill δ x s := by
  exact le_trans (le_mul_of_one_le_right (by positivity) (by simp)) (charge_area x d h)

theorem charge_grid (x : Task F) (d : 0 < δ) (h : 0 < s) :
    ((axes x:ℝ)+1)*((height x:ℝ)+1) ≤ bill δ x s := by
  apply le_trans _ (cost_area x d h)
  gcongr; exact le_add_of_nonneg_left (by positivity)


theorem Fits.sub (v : Fits A c e x) : height x ≤ axes x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,k⟩ := v.prepared
  change height x ≤ (prep x).1.1.1.1.1
  rw [k.length]
  exact k.stack.root.data.bound

theorem Fits.bounds (v : Fits A c e x) (a : s*s ≤ b) :
    top x s ≤ 42*(r+1)+b ∧ span x s ≤ 42*(p+r+1)+b := by
  have u : height x ≤ 2*r := v.stored.rows
  have w : axes x ≤ 2*(p+r) := v.stored.span
  unfold top span
  rw [v.rows]
  omega

theorem billed {H W : ℕ} (d : 0 < δ) (h : 0 < s)
    (sz : top x s ≤ H) (wd : span x s ≤ W)
    (t : horizon x ≤ s*s) :
    bill δ x s ≤ (H:ℝ)^δ * ((3*s*(H*W)*(logFactor W)^3:ℕ):ℝ) := by
  have l : s*s ≤ H := le_trans (Nat.le_add_left ..) sz
  have v : portions (top x s) s (2*horizon x) ≤ 3*s := by
    apply (min_le_left ..).trans
    have u : (2*horizon x)/s ≤ 2*s := by
      apply Nat.le_of_mul_le_mul_right _ h
      exact (Nat.div_mul_le_self _ _).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t)
    omega
  have z : logFactor (span x s) ≤ logFactor W :=
    Nat.log_mono_right (Nat.add_le_add_right wd _)
  unfold bill
  gcongr
end NR15.Flag.Motion
