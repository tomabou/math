import GMP.Invoices.Unit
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

variable {b : ℕ} {ℓ : Tracks.Ledger G}
open GMP.Structures
open GMP.Panels.FrozenChart
variable {E : Type} {cpu : Machine E} {a₀ d₀ j : ℕ}
namespace Estimate
open GMP.Time
variable {len : ℕ} (hn : 0 < n) (short : (len:ℝ) ≤ scale n (1/8))

include hn short

theorem price_factor (j : ℕ) :
    1 ≤ Budget.scalar n len j := by
  rw [(Budget.small short).1]
  exact one_le_mul_of_one_le_of_one_le (scale_ge_one hn (by norm_num)) (one_le_pow₀ (W_one hn))

theorem units (j : ℕ) :
    ((budget n j : ℕ) : ℝ) ≤ 3^j * Budget.scalar n len j := by
  rw [(Budget.small short).1]
  have a := scale_ge_one hn (by norm_num : (0:ℝ) ≤ 1/64)
  exact (Bounds.logs hn j).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (pow_nonneg (W_nonneg n) _) a) (by positivity))

theorem movement (pos : 0 < len) (j : ℕ) :
    (budget n j : ℝ)*len ≤ 3^j * Budget.motion n len j := by
  have bound := mul_le_mul_of_nonneg_right (units hn short j) (Nat.cast_nonneg len)
  have agree := (Budget.small (c := j) short).1
  rw [agree] at bound
  rw [Budget.motion_h short,Budget.hMove]
  have e : (len:ℝ) ≤ (len:ℝ)^2 :=
    le_self_pow₀ (by exact_mod_cast pos) (by decide)
  have f := scale_nonneg n (1/64)
  have u := W_nonneg n
  exact bound.trans (calc
    _ = 3^j * (scale n (1/64) * (len:ℝ) * W n^j) := by ring
    _ ≤ _ := by gcongr)

theorem price_scale (j m p : ℕ) :
    (((Bounds.t n m len p).A * len * budget n j : ℕ) : ℝ)
      ≤ 8*3^j * Budget.scalar n len j * Budget.spread n len := by
  obtain ⟨a,b⟩ := Budget.small (c := j) short
  have c : ((Bounds.t n m len p).A:ℝ) ≤ 8*scale n (1/64) :=
    (Bounds.ratio hn).trans (mul_le_mul_of_nonneg_left
      (scale_mono hn (by norm_num)) (by norm_num))
  rw [a,b,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ 8*scale n (1/64)*len*(3^j*W n^j) :=
      mul_le_mul (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg len)) (Bounds.logs hn j)
        (Nat.cast_nonneg _) (by have := scale_nonneg n (1/64); positivity)
    _ = _ := by ring

end Estimate
end GMP.Records
