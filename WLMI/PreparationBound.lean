import WLMI.Prepared

/-!
# Paying for the entire construction

The only case where the logarithm of the number of columns can exceed
six times the logarithm of the number of rows has multiplicity one.
Here the initial scan and the polynomial in the larger logarithm are
both bounded by a constant times the number of columns.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (RawCode)
open LV WLMI.Uniform Epilogue

variable {r n : ℕ}

open Skin.Final (volume size_volume as_volume log_bound)

def charge (k : ℕ) := 43+8^k+3^k*(4*k^k)

theorem setup_bound (k r n : ℕ) :
    work k r n ≤ budget (charge k) k (max 1 n) (max 1 r) := by
  set N := max 1 n
  set R := max 1 r
  have hr : 1 ≤ R := le_max_left ..
  have hn : 1 ≤ N := le_max_left ..
  have hp := log_pos hr
  have hs := size_volume hr N k
  have he : N ≤ volume N R k := (Nat.le_mul_of_pos_right _ hr).trans hs
  have hf : R ≤ volume N R k := (Nat.le_mul_of_pos_left _ hn).trans hs
  have h0 : 28*max r n + 15 ≤ 43*volume N R k := by omega
  rw [as_volume]
  unfold charge work
  rw [add_mul,add_mul,add_assoc (43*volume N R k)]
  refine Nat.add_le_add h0 ?_
  by_cases h : n ≤ r^6
  · apply le_trans _ (Nat.le_add_right ..)
    have hc : max r n ≤ R^6 :=
      (max_le (Nat.le_self_pow (by decide) _) h).trans (Nat.pow_le_pow_left (le_max_right ..) _)
    have hl : Nat.clog 2 (max r n)+2 ≤ 8*logR R := by
      have hd : Nat.clog 2 (max r n) ≤ logR (max r n) :=
        Nat.clog_mono_right _ (Nat.le_mul_of_pos_left _ (by decide))
      have := log_bound hc
      omega
    rw [quota,ite_eq_left h]
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right (N*R) (show 0 < MM.root R from Nat.succ_pos _)) (Nat.pow_le_pow_left hl k)).trans_eq
      (by unfold volume; rw [mul_pow]; ring)
  · apply le_trans _ (Nat.le_add_left ..)
    have hw := (Nat.le_self_pow (by decide : 6 ≠ 0) r).trans (le_of_not_ge h)
    have hv := log_pos hn
    have hl : Nat.clog 2 (max r n)+2 ≤ 3*logR N := by
      have hd : Nat.clog 2 (max r n) ≤ logR N := Nat.clog_mono_right _ (le_trans
        (max_le (hw.trans (le_max_right ..)) (le_max_right ..)) (Nat.le_mul_of_pos_left _ (by decide)))
      omega
    rw [quota,ite_eq_right h,one_mul]
    refine (Nat.pow_le_pow_left hl k).trans ?_
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ ((polylog_bound hn k).trans (Nat.mul_le_mul_left _ he))

end WLMI.Setup
