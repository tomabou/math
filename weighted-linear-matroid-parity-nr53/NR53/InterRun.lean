import NR53.InterLoop
import NR53.RivalReprise

/-! Include initialization of the root and its designated solution. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}
open Ordinary.Route

theorem run_bent (h : 0 < δ) (y : I → Loom F) (v N : I → ℕ)
    (p : ∀ i, 0 < (y i).r) (a : ∀ i, (y i).r ≤ (v i)^12)
    (b : ∀ i, spanSize (y i).baseInput ≤ N i)
    {f : Service F} (w : Charged (2+δ) (oneRate (2+δ)) f) (U : I → ℕ)
    (u : ∀ i, 0 < v i → (v i)^12 ≤ U i) (C : ℕ)
    (bound : ∀ i, bentBill (oneRate (2+δ)) f (y i).baseInput (y i).start (y i).r ≤
        (C:ℝ)*((U i:ℝ)*rate δ (v i) (N i))) :
    Paid F y (fun i => output f (y i).baseInput (y i).start (y i).r)
      (fun i => (U i:ℝ)*rate δ (v i) (N i)) := by
  have z := enter y p (T:=fun i => (U i:ℝ)*rate δ (v i) (N i)) (by
    intro i
    have j := room (x:=(y i).baseInput) h.le (p i) (a i) (b i) (g:=1) le_rfl
    have v₀ : 0 < v i := Nat.pos_of_ne_zero fun t => by
      have l := (p i).trans_le (a i)
      simp [t] at l
    rw [Real.rpow_one] at j
    exact j.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (u i v₀))
      (by unfold multiplier; positivity)))
  have t := w.loop_bent (by linarith) (fun i => (y i).baseInput) (fun i => (y i).start)
    (fun i => (y i).r) (fun i => valid _ (y i).sized) p
  exact (z.pair z.fst.fst.fst.fst).seq (t.grow C bound)

end NR53.Interval
