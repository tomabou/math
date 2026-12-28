import GMP.Mid.Degree

/-! # Scalar and movement allowances in the middle regimes -/

namespace GMP.Records

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
open GMP.Shell.Meta

variable {b cap r q : ℕ} {ℓ : Tracks.Ledger G}
open GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open Estimate (access budget multiplier)
variable {Y : Type} {sys : Posts.System Tracks.Badge Y} {tax : Fees} {a₀ d₀ j : ℕ}
namespace Middle

open GMP.Time
variable {len : ℕ} (hn : 0 < n) (lo : scale n (1/8) < (len:ℝ))
  (hi : (len:ℝ) ≤ scale n cutoff)


include hn lo hi in
theorem units (j : ℕ) :
    (budget n j : ℝ) ≤ 3^j * Budget.scalar n len j := by
  rw [(Budget.median lo hi).1]
  exact (Bounds.logs hn j).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (pow_nonneg (W_nonneg n) _)
      (scale_ge_one hn (by norm_num))) (by positivity))

include hn lo hi in
theorem price_scale (j m p : ℕ) :
    (((Bounds.t n m len p).A * budget n j : ℕ) : ℝ)
      ≤ 8*3^j * Budget.scalar n len j * Budget.spread n len := by
  obtain ⟨a,b⟩ := Budget.median (c := j) lo hi
  rw [a,b,Nat.cast_mul]
  calc
    _ ≤ 8*scale n (1/4096)*(3^j*W n^j) :=
      mul_le_mul (Bounds.ratio hn) (Bounds.logs hn j)
        (Nat.cast_nonneg _) (by have := scale_nonneg n (1/4096); positivity)
    _ = _ := by ring

include hn in
theorem movement (j : ℕ) {p t : ℝ}
    (how : Budget.motion n len j = Budget.jMove n len j p t)
    (pos : 0 < Time.cap n len p) (one : 1 ≤ t) :
    (budget n j : ℝ)*len ≤ 3^j * Budget.motion n len j := by
  have a := scale_ge_one hn (by norm_num : (0:ℝ) ≤ 1/64)
  have b := Real.one_le_rpow (by exact_mod_cast pos : (1:ℝ) ≤ Time.cap n len p)
    (sub_nonneg.mpr one)
  have c := W_nonneg n
  rw [how,Budget.jMove]
  calc
    _ ≤ (3^j*W n^j)*len := mul_le_mul_of_nonneg_right (Bounds.logs hn j) (Nat.cast_nonneg _)
    _ = 3^j * (1*(len:ℝ)*1*W n^j) := by ring
    _ ≤ _ := by gcongr

end Middle
end GMP.Records
