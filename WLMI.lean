import WLMI.BodyHeight.Polynomial
import WLMI.BodyHeight.PriceSites
import WLMI.BodyHeight.Uniform
import WLMI.ColorHeight.Mixed
import WLMI.Extension.AllTapes
import WLMI.FormulaBits.Validation
import WLMI.FullRun
import WLMI.History.Numerals
import WLMI.History.Total
import WLMI.NumberHeight.Whole
import WLMI.PivotBits.ObserveAll
import WLMI.SetupHeight.Fixed
import WLMI.SetupHeight.Prepared
import WLMI.ThreadBits.Applied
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

/-- The same preparation certificate is valid at every field universe. -/
private theorem prepared_run {C d D k : ℕ} {p : Compiler}
    (h : ∀ r n : ℕ, (p.run (r,n)).2 ≤ work k r n ∧
      Uniform.Implements (p.run (r,n)).1 r n
        (budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3))
    (r n : ℕ) (K : Type u) [Field K] [DecidableEq K] (x : Input K r n) :
    (∀ w : Tape p r n, Optimal x (run p x w).1 ∧
      (run p x w).2 ≤ (8*charge k*k^k+D+73) * max 1 n * (max 1 r)^3) ∧
    expectation p x ≤ ↑(2*(charge k+C+73) : ℕ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
      Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^(k+d) := by
  obtain ⟨hb,hs⟩ := h r n
  obtain ⟨hw,hm⟩ := report_run (solution p x hs)
  obtain ⟨u,v⟩ := total_bound (by omega) (by omega) (hb.trans (setup_bound k r n))
    (ioTime_le r n) C d D
  exact ⟨fun w => ⟨(hw w).1,(hw w).2.trans u⟩,hm.trans v⟩

/-- One program, both arithmetic estimates and the binary bounds. The maximum
and the scalar sum are bounded on all rational runs by polynomials in the
input size alone. The local estimate additionally records the cost actually
observed on an individual tape. -/
theorem uniform_trace :
    ∃ (C d D : ℕ) (p : Compiler),
    (∀ (r n : ℕ) (K : Type u) [Field K] [DecidableEq K] (x : Input K r n),
      (∀ ξ : Tape p r n, Optimal x (run p x ξ).1 ∧
        (run p x ξ).2 ≤ D * max 1 n * (max 1 r)^3) ∧
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d) ∧
    (∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ),
      let x := WeightBits.input A B w
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d ∧
      ∀ ξ : Tape p r n,
        let t := (run p x ξ).2
        let h := History.bound (History.inputBits A B w) t (History.localBits p x ξ)
        Optimal x (run p x ξ).1 ∧ t ≤ D * max 1 n * (max 1 r)^3 ∧
        (WeightBits.SetupBits.history p (r,n)).length + (History.body p x ξ).events.length ≤ t ∧
        History.Short p x ξ h ∧
        ∀ f, History.Selects (History.body p x ξ).events f →
          History.summed p x ξ f ≤ t*(2*h+3)) ∧
    (∃ M e : ℕ, ∀ r n, SetupPeak p r n (M * (1+r+n)^e)) ∧
    LinearFamily p D ∧
    (∃ R : Epilogue.Resources, Routed p R ∧ ThreadBits.Sourced R) ∧
    History.PolynomialBits p ∧ History.PolynomialTotal p := by
  obtain ⟨C,d,D,k,p,h,s,gs,R,hr,src⟩ := prepared_sourced
  have ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (WeightBits.input A B w) ξ).2 ≤
        (8*charge k*k^k+D+73) * max 1 n * (max 1 r)^3 :=
    fun r n A B w ξ => ((prepared_run h r n ℚ (WeightBits.input A B w)).1 ξ).2
  have bits := src.polynomial hr s ht
  refine ⟨2*(charge k+C+73),k+d,8*charge k*k^k+D+73,p,prepared_run h,?_,gs,
    linear_family gs ht,⟨R,hr,src⟩,bits,History.PolynomialBits.total ht bits⟩
  intro r n A B w
  obtain ⟨hw,hm⟩ := prepared_run h r n ℚ (WeightBits.input A B w)
  exact ⟨hm,fun ξ => ⟨(hw ξ).1,(hw ξ).2,History.actual p A B w ξ⟩⟩

/-- The common program is fixed before the field and the dimensions. Over
an arbitrary field the weights may be real. If both matrices and the weights
are rational then each intermediate scalar has at most M times the e-th power
of the input length in bits, even on tapes with interrupted trials. -/
theorem uniform_rational :
    ∃ (C d D M e : ℕ) (p : Compiler),
    (∀ (r n : ℕ) (K : Type u) [Field K] [DecidableEq K] (x : Input K r n),
      (∀ ξ : Tape p r n, Optimal x (run p x ξ).1 ∧
        (run p x ξ).2 ≤ D * max 1 n * (max 1 r)^3) ∧
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d) ∧
    (∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ),
      let x := WeightBits.input A B w
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d ∧
      ∀ ξ : Tape p r n,
        Optimal x (run p x ξ).1 ∧ (run p x ξ).2 ≤ D * max 1 n * (max 1 r)^3 ∧
        History.BinaryRun p x ξ (M * (History.inputBits A B w)^e)) := by
  obtain ⟨C,d,D,p,h,a,_,_,_,_,b⟩ := uniform_trace.{u}
  obtain ⟨M,e,hb⟩ := b.binary
  refine ⟨C,d,D,M,e,p,h,?_⟩
  intro r n A B w
  obtain ⟨ht,hs⟩ := a r n A B w
  exact ⟨ht,fun ξ => ⟨(hs ξ).1,(hs ξ).2.1,hb r n A B w ξ⟩⟩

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
  obtain ⟨C,d,D,_,_,p,h,_⟩ := uniform_rational.{u}
  exact ⟨C,d,D,p,h⟩

end WLMI
