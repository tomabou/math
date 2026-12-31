import Rank2.Internal.FromAtoms

/-! Uniform per-slot charges for the variable-size leaf calls. A
leaf of cardinality k only spends O((1+k)(1+m)^(s-1)) when the
atomic solver is bounded by O((1+k)^s). -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial Growth

variable {m k : ℕ} {D s : ℝ} {w : ℕ → ℕ}

def tariff (D s : ℝ) (m : ℕ) := ⌈D*(width m : ℝ)^(s-1)⌉₊
def price (D s : ℝ) (m : ℕ) := 210*(1+m)+tariff D s m

theorem leaf_arithmetic (hk : k ≤ m) (r : ℕ) (hw : w k ≤ (1+k)*r) :
    leafW m k w ≤ (1+k)*(210*(1+m)+r) := by
  unfold leafW dispatchW subW Read.dataW Read.scatterW Code.matCost
  nlinarith [Nat.mul_le_mul_left k hk]

theorem tariff_ok (hD : 0 < D) (hs : 2 ≤ s) (hk : k ≤ m)
    (hw : (w k : ℝ) ≤ D*(width k : ℝ)^s) :
    leafW m k w ≤ (1+k)*price D s m := by
  apply leaf_arithmetic hk
  have hle : (width k : ℝ) ≤ width m := by exact_mod_cast Nat.add_le_add_left hk 1
  have hp : 0 < (width k : ℝ) := by unfold width; positivity
  have ht : D*(width k : ℝ)^(s-1) ≤ (tariff D s m : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hle (by linarith)) hD.le).trans
      (Nat.le_ceil _)
  have he : D*(width k : ℝ)^s = (width k : ℝ)*(D*(width k : ℝ)^(s-1)) := by
    have hf := Real.rpow_add hp 1 (s-1)
    rw [show 1+(s-1)=s by ring,Real.rpow_one] at hf
    rw [hf,mul_left_comm]
  rw [he] at hw
  exact_mod_cast hw.trans (mul_le_mul_of_nonneg_left ht hp.le)

theorem tariff_growth (hD : 0 < D) (hs : 2 ≤ s) :
    Growth id (s-1) (tariff D s) := by
  refine ⟨D+1,by positivity,fun m => ?_⟩
  have hm : (1:ℝ) ≤ (width m : ℝ) := by exact_mod_cast Nat.le_add_right 1 m
  have hp := Real.one_le_rpow hm (by linarith : 0 ≤ s-1)
  have ht : (tariff D s m : ℝ) < D*(width m : ℝ)^(s-1)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  change _ ≤ (D+1)*(width m : ℝ)^(s-1)
  linarith

theorem price_growth (hD : 0 < D) (hs : 2 ≤ s) :
    Growth id (s-1) (price D s) := by
  have hh := (((one (id : ℕ → ℕ)).pre (by norm_num) 1).left 210).lift
    (by linarith : (1:ℝ) ≤ s-1)
  exact hh.add (tariff_growth hD hs)

theorem leaves_growth (hD : 0 < D) (hs : 2 ≤ s) :
    Growth id s (fun m => leavesW m (price D s m)) := by
  have hm := one (id : ℕ → ℕ)
  have hs' : (1:ℝ) ≤ s := by linarith
  have hc := ((hm.left 4).mul (price_growth hD hs)).lift (by linarith : 1 + (s-1) ≤ s)
  exact (hc.add (hm.lift hs')).add (((hm.right 3).pre (by norm_num) 1).lift hs')

theorem partition_growth : Growth id 2 partitionW := by
  have h : (0:ℝ) ≤ 1 := by norm_num
  have h₁ : (1:ℝ) ≤ 2 := by norm_num
  have h₂ : (1:ℝ) + 1 ≤ 2 := by norm_num
  have hm := one (id : ℕ → ℕ)
  have matrix (a : ℕ) := (hm.mul ((hm.right a).plus h 2)).lift h₂
  have p₁ := matrix (Gate.edgeW+2)
  have p₂ := matrix (Gate.crossW+48)
  have p₃ := ((hm.left 9).lift h₁).add (((hm.left 2).mul
    ((hm.left 57).pre h 9)).lift h₂)
  have p₄ := (((hm.left 9).pre h 1).lift h₁).add ((hm.mul
    ((hm.left 49).pre h 8)).lift h₂)
  have p₅ := (((hm.left 12).plus h 3).lift h₁).add ((hm.mul
    ((hm.left 25).plus h 5)).lift h₂)
  have pw := hm.plus h 1
  have p₆ := (pw.mul pw).lift h₂
  have p₆' : Growth id 2 (fun m : ℕ => (m+1)^2) := by simpa only [sq,id] using p₆
  have p₇ := (((hm.left 6).pre h 1).lift h₁).add (p₆'.right (11*Gate.crossW+958))
  exact p₁.add ((p₅.add p₇).add (p₂.add (p₃.add p₄)))

theorem from_growth (hD : 0 < D) (hs : 2 ≤ s) :
    Growth id s (fun m => fromW m (price D s m)) := by
  have hm := one (id : ℕ → ℕ)
  have he : (1:ℝ) ≤ s := by linarith
  have hp := ((Bridge.area_growth id 4).lift hs).add ((hm.right 8).lift he)
  have ht := ((hm.mul hm).lift (by linarith : (1:ℝ)+1 ≤ s)).right (Read.detectW 4 42+1)
  have hv := ((hm.right (4*(24+Read.dataW 4 42+cap (Frag.choose 4)+32+1)+1+2)).pre
    (by norm_num) 1).lift he
  exact hp.add (ht.add (hv.add ((partition_growth.lift hs).add (leaves_growth hD hs))))

end Rank2.Internal.Cut

