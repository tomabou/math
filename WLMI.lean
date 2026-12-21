import WLMI.FullRun
import Mathlib.Analysis.Real.Sqrt

/-!
# A single Las Vegas algorithm with construction and execution charged

All quantifiers over dimensions, fields and instances follow the choice
of a single finite program. Every tape terminates with three correct
answers. Only the faster of the two bounds is in expectation.
-/
noncomputable section
namespace WLMI
open LV Twin Setup

theorem expected_bound {r : ℕ} (hr : 0 < r) (C d n : ℕ) :
    (budget C d n r : ℝ) ≤ ↑(2*C : ℕ) * (n:ℝ) * r * Real.sqrt r * (logR r:ℝ)^d := by
  have hh : (MM.root r : ℝ)^2 ≤ 4*(r:ℝ) := by exact_mod_cast MM.root_bound hr
  have hi : (MM.root r : ℝ) ≤ 2 * Real.sqrt r := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (r:ℝ) by positivity),Real.sqrt_nonneg (r:ℝ)]
  unfold budget
  push_cast
  calc
    _ ≤ (C:ℝ)*n*r*(2*Real.sqrt r)*(logR r:ℝ)^d := by gcongr
    _ = _ := by ring

theorem total_bound {N R setup out A k : ℕ}
    (hn : 0 < N) (hr : 0 < R) (hs : setup ≤ budget A k N R) (ho : out ≤ 73*N*R)
    (C d D : ℕ) :
    (setup + D*N*R^3 + out ≤ (8*A*k^k+D+73)*N*R^3) ∧
    ((setup + budget C d N R + out : ℕ) : ℝ) ≤
      ↑(2*(A+C+73) : ℕ) * (N:ℝ) * R * Real.sqrt R * (logR R:ℝ)^(k+d) := by
  constructor
  · have ht := ho.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) R))
    exact (Nat.add_le_add (Nat.add_le_add_right (hs.trans (budget_worst hr ..)) _) ht).trans_eq
      (by ring)
  · have ht := hs.trans (Epilogue.more hr le_rfl (Nat.le_add_right k d))
    have he := Epilogue.more (n:=N) hr (le_refl C) (Nat.le_add_left d k)
    have hu : out ≤ budget 73 (k+d) N R := by
      rw [mul_assoc] at ho
      refine (ho.trans (Nat.mul_le_mul_left 73 (budget_ge hn hr (k+d) 0).2.1)).trans_eq ?_
      unfold budget
      ring
    apply le_trans _ (expected_bound hr (A+C+73) (k+d) N)
    exact_mod_cast (Nat.add_le_add (Nat.add_le_add ht he) hu).trans_eq
      (show budget A (k+d) N R + budget C (k+d) N R + budget 73 (k+d) N R =
        budget (A+C+73) (k+d) N R by unfold budget; ring)

/-- Weighted linear matroid intersection, for all sizes and fields. The
cost includes reading the input, generating the code and fair bits,
and constructing all three arrays of membership flags.
No assumption on input magnitudes or characteristic. -/
theorem uniform :
    ∃ (C d D : ℕ) (p : Compiler), ∀ (r n : ℕ) (K : Type u) [Field K] [DecidableEq K]
      (x : Input K r n),
      (∀ w : Tape p r n, Optimal x (run p x w).1 ∧
        (run p x w).2 ≤ D * max 1 n * (max 1 r)^3) ∧
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d := by
  obtain ⟨C,d,D,k,p,h⟩ := prepared
  refine ⟨2*(charge k+C+73),k+d,8*charge k*k^k+D+73,p,?_⟩
  intro r n K _ _ x
  obtain ⟨hb,hs⟩ := h r n
  obtain ⟨hw,hm⟩ := report_run (solution p x hs)
  obtain ⟨u,v⟩ := total_bound (by omega) (by omega) (hb.trans (setup_bound k r n))
    (ioTime_le r n) C d D
  exact ⟨fun w => ⟨(hw w).1,(hw w).2.trans u⟩,hm.trans v⟩

end WLMI
