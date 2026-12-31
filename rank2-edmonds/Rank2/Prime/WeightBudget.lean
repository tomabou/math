import Rank2.Prime.WeightLoop
import Rank2.Internal.PanelWork

/-! Fourth-root pivot rounds and a three-quarter-power degree cutoff. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Weight
open Growth
variable {α : Type} {m w : α → ℕ} {ε s : ℝ}

def root (m : ℕ) := Nat.sqrt (Nat.sqrt (width m)) + 1
def cutoff (m : ℕ) := root m * root m * root m

theorem slots (m : ℕ) : m ≤ root m * cutoff m := by
  have hh : width m < (Nat.sqrt (width m)+1)*(Nat.sqrt (width m)+1) := Nat.lt_succ_sqrt _
  have hs : Nat.sqrt (width m) + 1 ≤ root m * root m := Nat.lt_succ_sqrt _
  have he := hh.trans_le (Nat.mul_le_mul hs hs)
  unfold width at he
  rw [cutoff,show root m * (root m * root m * root m) = root m * root m * (root m * root m)
    by ring]
  omega

theorem roots (m : α → ℕ) : Growth m (1/4) (fun a => root (m a)) := by
  have he : Growth m (1/4) (fun a => Nat.sqrt (Nat.sqrt (width (m a)))) := by
    refine ⟨1,by norm_num,fun a => ?_⟩
    rw [one_mul,show (1:ℝ)/4 = 1/2*(1/2) by norm_num,Real.rpow_mul (by positivity),
      ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have ht (n : ℕ) : Nat.sqrt n ^ 2 ≤ n := by rw [sq];exact Nat.sqrt_le _
    have hh := (Nat.pow_le_pow_left (ht (Nat.sqrt (width (m a)))) 2).trans
      (ht (width (m a)))
    unfold width at hh
    exact_mod_cast hh
  exact he.plus (by norm_num) 1

theorem cutoffs (m : α → ℕ) : Growth m (3/4) (fun a => cutoff (m a)) :=
  (((roots m).mul (roots m)).mul (roots m)).lift (by norm_num)

theorem prep_growth (m : α → ℕ) : Growth m 2 (fun a => prepW (m a)) := by
  have hn := Growth.one m
  have hm := ((hn.right 3).add (hn.right (frame+2))).add ((hn.left 14).pre (by norm_num) 1)
  exact (hn.mul (hm.plus (by norm_num) 2)).lift (by norm_num)

theorem representatives (m : α → ℕ) : Growth m 2 (fun a => allW (m a)) :=
  ((Growth.one m).mul ((((Growth.one m).right (tariff+1)).plus (by norm_num) 1).plus
    (by norm_num) 2)).lift (by norm_num)

theorem round_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun a => roundW (m a) (w a)) := by
  have hp : 0 ≤ s := by linarith
  have ht := (((Star.probe_growth hs tariff hw).plus hp 2).left
    (Fintype.card Gate)).plus hp chooseW
  have hu := ((((Star.pairs m).left 4).right (charge+1)).lift hs).add (ht.pre hp charge)
  exact ((representatives m).lift hs).add (hu.pre hp 7)

theorem step_growth (hs : 2 ≤ s) (hw : Growth m s w) :
    Growth m s (fun a => roundStep (m a) (w a)) := by
  have hp : 0 ≤ s := by linarith
  have ht := (Growth.one m).lift (by linarith : 1 ≤ s)
  have hu := (round_growth hs hw).pre hp 1
  have hv := ((ht.right (frame+2)).plus hp 0).pre hp 1
  exact ((prep_growth m).lift hs).add ((ht.right 5).add (hu.add hv))

theorem sparse_growth (m : α → ℕ) : Growth m (5/2)
    (fun a => sparseW (m a) (cutoff (m a))) := by
  have hn := cutoffs m
  exact (((((Growth.one m).mul (hn.mul hn)).right (charge+1)).plus
    (by norm_num) (charge+4)).lift (by norm_num))

theorem total_growth (he : 0 < ε) (hw : Growth m (9/4+ε) w) :
    Growth m (5/2+ε) (fun a => total (m a) (cutoff (m a)) (root (m a)) (w a)) := by
  have h₁ := ((Growth.one m).right 3).lift (by linarith : 1 ≤ 5/2+ε)
  have h₂ := (sparse_growth m).lift (by linarith : 5/2 ≤ 5/2+ε)
  have h₃ := ((roots m).mul (step_growth (by linarith) hw)).lift
    (by linarith : 1/4+(9/4+ε) ≤ 5/2+ε)
  exact h₁.add (h₂.add h₃)

end Weight

end Rank2.Prime
