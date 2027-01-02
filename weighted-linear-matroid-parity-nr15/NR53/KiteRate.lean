import NR53.KiteCall
import NR53.WrenCrown
import NR53.AdaptSize

/-! Control the two scans and ordinary charge in a common scale without affecting the program's choice of tier. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset Skew Skew.Hubs Wedge Wedge.Recover
open Rack Recovery Recovery.Book Front Ordinary
open Recovery.Extract Substitute.Pool NR53.Interval Branched.Rescan.Period
variable {F U H : Type} [Field F] [DecidableEq F]
  {a : Command F} {D : Skew.Family F (Fin a.1.1.1) U} {R : Hubs D H} {S : Set H}
  {π σ : Fin a.1.1.1 → ℤ} {Q : H → Tagged F (Fin a.1.1.1) (Fin a.2.1.1.2)}
  {A : Form F (Fin a.1.1.1 → F)} {cost : Fin a.2.1.1.2 → ℤ} {B : H → Set (Fin a.2.1.1.2)}
  {u : ↥(chosen a.2.2.1.1 a.2.2.1.2.1.2) → Fin a.1.1.1}
  {δ β : ℝ} {m W j k n : ℕ} {p : Extract.Machine F k δ} {w : H → ℕ}
open Recovery.Upper
variable {c N u₀ o i t : ℕ} {z : Extract.Readout F × ℕ}

structure Scale (δ β : ℝ) (m W j n N c : ℕ) (a : Command F) : Prop where
  rows : a.2.2.1.1 + a.2.1.1.2 ≤ c*N
  span : a.1.1.1 + a.2.2.1.1 ≤ c*N
  small : n ≤ N
  counters : Bounds δ (dispatch a).2.1 N c m W (j+1) β

def runCoeff (p : Extract.Machine F k δ) (c : ℕ) :=
  (p.prepareC:ℝ) * (c+1:ℝ) + (p.findC + p.topC * crownCoeff δ c + p.decodeC * (c+1:ℝ))

theorem runCoeff_nn (e : 0 < δ) (p : Extract.Machine F k δ) (c : ℕ) :
    0 ≤ runCoeff p c := by
  have := crownCoeff_nn e c
  unfold runCoeff
  positivity

def work (k o : ℕ) (a : Command F) := net k (dispatch a)+(dispatch a).2.1^o

theorem command_charge (e : 0 < δ) (h : n ≤ N) (o : ℕ) :
    charge k δ (dispatch a) n ≤
      (work k o a:ℝ)*Interval.rate δ (dispatch a).2.1 N := by
  unfold Extract.charge work
  exact mul_le_mul (Nat.cast_le.mpr (Nat.le_add_right _ _))
    (rate_mono e le_rfl h) (by unfold Interval.rate Ordinary.Route.multiplier; positivity)
    (by positivity)

/-! Include the ordinary search term in the envelope shared by all remaining charges. -/
theorem work_lift {x C : ℝ} (a : Command F) (k : ℕ) (b : 0 ≤ C)
    (h : x ≤ C*((dispatch a).2.1:ℝ)^o*Interval.rate δ (dispatch a).2.1 N) :
    x ≤ C*((work k o a:ℝ)*Interval.rate δ (dispatch a).2.1 N) := by
  rw [← mul_assoc]
  have l : ((dispatch a).2.1:ℝ)^o ≤ (work k o a:ℝ) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l b)
    (by unfold Interval.rate Ordinary.Route.multiplier; positivity))

theorem command_scan (a : Command F) (k o : ℕ) {g h : ℕ}
    (q : 0 < (dispatch a).2.1) (e : 0 < δ) (r : 0 < N) (s : g+h ≤ c*N) :
    (g:ℝ)+h+1 ≤ (c+1:ℝ)*((work k o a:ℝ)*Interval.rate δ (dispatch a).2.1 N) := by
  rw [← Nat.cast_add]
  exact work_lift a k (by positivity) (mask_scan q e r s o)

/-! A single work formula covers both classifications of an interval. Only the estimates for the two observed counts change. -/
theorem issuedCost.price (e : 0 < δ) (r : 0 < N) (q : 0 < (dispatch a).2.1)
    (h : Scale δ β m W j n N c a) (v : issuedCost p β m W j n a z)
    (b : 3*(dispatch a).1.length z.1.1.1 ≤ c*(dispatch a).2.1^i)
    (f : usedLabels a.2.1.1.2 z.1.1 ≤ c*(dispatch a).2.1^i)
    (g : i ≤ 12) (l : (i:ℝ)*(5/4) = t) (u : t ≤ o) (d : 14 ≤ o) :
    (z.2:ℝ) ≤ runCoeff p c * ((work k o a:ℝ)*Interval.rate δ (dispatch a).2.1 N) := by
  obtain ⟨b₀,hb,time⟩ := v
  have v₁ := command_scan a k o q e r h.span
  have v₂ := command_charge (a:=a) (k:=k) e h.small o
  have v₃ := work_lift a k (crownCoeff_nn e c)
    (crown_bound q e r h.counters (hb.trans b) f g l u d)
  have v₄ := command_scan a k o q e r h.rows
  refine time.trans ?_
  have plus {x y : ℝ} (z : ℕ) (a : x ≤ y) := mul_le_mul_of_nonneg_left a
    (Nat.cast_nonneg (α:=ℝ) z)
  refine (add_le_add (plus p.prepareC v₁) (add_le_add
    (add_le_add (plus p.findC v₂) (plus p.topC v₃)) (plus p.decodeC v₄))).trans_eq ?_
  unfold runCoeff
  ring

end NR53.Packing
