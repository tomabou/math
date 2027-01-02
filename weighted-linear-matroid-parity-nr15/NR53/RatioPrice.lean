import NR53.OblongBill
import NR53.RatioNatural

/-! A single tariff for all widths. The additional columns are computed from the row count by a scalar square-root scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.WideChoice
open Finset Elim Oblong
variable {F : Type} [Field F] [DecidableEq F] {s δ : ℝ} {I : Type*}
  {n m k t w r : ℕ} {T : I → ℝ}

def span (n t : ℕ) := t + n*(n.sqrt+1)
def price (s : ℝ) (n t : ℕ) := wideTime s n (span n t)

theorem enough (n t : ℕ) : n ≤ span n t :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos n.sqrt)).trans (Nat.le_add_left ..)

theorem old (n t : ℕ) : t ≤ span n t := Nat.le_add_right .. 

theorem cube (n t : ℕ) : n^3 ≤ span n t ^ 2 := by
  refine le_trans ?_ (Nat.pow_le_pow_left (show n*(n.sqrt+1) ≤ span n t from Nat.le_add_left ..) 2)
  rw [mul_pow,pow_succ n 2,pow_two (n.sqrt+1)]
  exact Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt n).le

theorem span_mono (a : n ≤ m) (b : t ≤ w) : span n t ≤ span m w :=
  Nat.add_le_add b (Nat.mul_le_mul a (Nat.add_le_add_right (Nat.sqrt_le_sqrt a) _))

theorem mono (h : 2 ≤ s) (a : n ≤ m) (b : t ≤ w) :
    price s n t ≤ price s m w := by
  unfold price wideTime
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr a) (by linarith))
    (Nat.cast_le.mpr (span_mono a b)) (by positivity) (by positivity)

theorem area (h : 2 ≤ s) (p : 0 < n) {a b : ℕ} (u : a ≤ n) (v : b ≤ span n t) :
    (a:ℝ) ≤ price s n t ∧ (b:ℝ) ≤ price s n t ∧ (a:ℝ)*b ≤ price s n t :=
  box_le p (p.trans_le (enough n t)) u v (wide_cover p h)

theorem budget (h : 2 ≤ s) {N : I → ℕ} (p : ∀ i, 0 < N i) (w : I → ℕ) :
    Budget (fun i => price s (N i) (w i)) := wide_budget p (fun _ => enough ..) h

theorem paid_span (F : Type) [Field F] [DecidableEq F] (n t : I → ℕ) (b : Budget T)
    (u : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => (n i,t i)) (fun i => span (n i) (t i)) T := by
  have z := Paid.input (F:=F) (a:=fun i => (n i,t i)) (T:=T)
  have a := z.fst.seq (Ordinary.Route.SquareRoot.paid_sqrt F n b u)
  let y := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  exact (z.pair a).thenFixed (y.fst.snd.inc (y.fst.fst.times (y.snd.inc (.num 1)))) b

theorem aspect (e : 0 < δ) : Aspect 2 3 (13/6+δ) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num
  linarith

end NR53.WideChoice
