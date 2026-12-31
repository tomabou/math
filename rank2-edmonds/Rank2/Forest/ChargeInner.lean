import Rank2.Forest.RateBounds

/-! Scalar and rectangular costs of an internal query, expressed
per row of the inspected tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def access (f : Rates) := 2*(f.c+20)+2

theorem charge (f : Rates) (j : Design m n p) : f.charge j + 2 ≤ access f*j.block := by
  have hb : 2 ≤ 2*j.block := Nat.le_mul_of_pos_right _ j.pos
  have hx := Nat.mul_le_mul_left (f.c+20) (block j)
  unfold access Rates.charge
  rw [add_mul _ 2 j.block,mul_assoc 2,mul_left_comm 2]
  exact Nat.add_le_add hx hb

theorem charge_le (f : Rates) (j : Design m n p) : f.charge j ≤ access f*j.block :=
  (Nat.le_add_right ..).trans (charge f j)

def inspection (j : Design m n p) (t : ℕ) := (j.block+width t)*root (width t)

theorem inspection_mono (j : Design m n p) : Monotone (inspection j) := by
  intro i k hi
  exact Nat.mul_le_mul (Nat.add_le_add_left (width_mono hi) _)
    (root_mono (width_mono hi))

theorem inspection_pos (j : Design m n p) (t : ℕ) : j.block ≤ inspection j t :=
  (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (root_pos (width_pos _)))

def queryCoeff (f : Rates) := 8*⌈f.slow⌉₊*MM.side 2 f.η

theorem part (f : Rates) (j : Design m n p) (hk : k ≤ m) :
    f.part j k ≤ queryCoeff f*loss f m*(width k*inspection j k) := by
  have hm : width (2*k) ≤ 2*width k := by unfold width;omega
  have hs : j.block+width (2*k) ≤ 2*(j.block+width k) := by omega
  have hr := (root_mono hm).trans (root_mul (by decide : 0 < 2) _)
  have ht := bulk f 2 (hm.trans (Nat.mul_le_mul_left _ (width_mono hk)))
  have ha : (j.block:ℝ)+width (2*k) ≤ 2*(j.block+width k:ℝ) := by exact_mod_cast hs
  have hd := f.charges.pos
  apply Nat.ceil_le.mpr
  calc
    _ ≤ (⌈f.slow⌉₊:ℝ)*(2*(j.block+width k:ℝ))*
        (width (2*k)*(root (width (2*k))*(MM.side (width (2*k)) f.η:ℝ))) :=
      mul_le_mul (mul_le_mul (Nat.le_ceil f.slow) ha (by positivity) (by positivity))
        (five (width_pos _)) (by positivity) (by positivity)
    _ ≤ (⌈f.slow⌉₊:ℝ)*(2*(j.block+width k:ℝ))*
        ((2*width k)*(2*root (width k)*((MM.side 2 f.η:ℝ)*loss f m))) := by
      gcongr
      · exact_mod_cast hm
      · exact_mod_cast hr
      · exact_mod_cast ht
    _ = _ := by unfold queryCoeff inspection;push_cast;ring

theorem decision (f : Rates) (j : Design m n p) (hk : k ≤ m) :
    ⌈f.inner*(width k:ℝ)^(9/4+f.η)⌉₊ ≤
      ⌈f.inner⌉₊*loss f m*(width k*inspection j k) := by
  have ht := (side_mono f.positive.le (width_mono hk)).trans (slack f m)
  apply Nat.ceil_le.mpr
  calc
    _ ≤ (⌈f.inner⌉₊:ℝ) * (width k*(width k*(root (width k)*(MM.side (width k) f.η:ℝ)))) :=
      mul_le_mul (Nat.le_ceil _) (nine (width_pos _)) (by positivity) (by positivity)
    _ ≤ (⌈f.inner⌉₊:ℝ) * (width k*((j.block+width k)*(root (width k)*(loss f m:ℝ)))) :=
      by gcongr; exact le_add_of_nonneg_left (by positivity)
    _ = _ := by unfold inspection;push_cast;ring

theorem read (f : Rates) (j : Design m n p) (k : ℕ) :
    Inner.blockCost k (f.charge j) ≤ 1000*access f*loss f m*(width k*inspection j k) := by
  calc
    _ ≤ 1000*width k*(access f*j.block) := Nat.mul_le_mul_left _ (charge ..)
    _ ≤ 1000*width k*(access f*inspection j k)*loss f m := by
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (loss_pos ..))
      gcongr
      exact inspection_pos ..
    _ = _ := by ring

def inquiry (f : Rates) := queryCoeff f + 1000*access f + ⌈f.inner⌉₊

theorem ask (f : Rates) (j : Design m n p) (hk : k ≤ m) (ht : k ≤ t) :
    Inner.fee f.inner f.η k (f.charge j) (f.part j k) ≤
      inquiry f*loss f m*(width k*inspection j t) := by
  have hp := Nat.add_le_add (Nat.add_le_add (part f j hk) (read f j k))
    (decision f j hk)
  apply hp.trans
  rw [← add_mul,← add_mul,← add_mul,← add_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (inspection_mono j ht))

end Rank2.Forest.Epoch.Finance

