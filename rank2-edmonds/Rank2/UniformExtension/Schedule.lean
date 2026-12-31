import Rank2.UniformExtension.Certified

/-! The compression cost is charged against the rectangular input term.
Repacking and all extension costs fit into the smaller width term. -/
set_option autoImplicit false
namespace Rank2.Dynamic
open Matrix Run Pencil Compress Assembly Extension Recovery Polynomial
open UniformExtension (Coupled Side display allowance)
open UniformDense (pass tick)
variable {K : Type} [Field K] {n p m d w v t b C G D c : ℕ}
    {a : Data n p m K} {B : Basic m K} {g : Gauge K}
    {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {w' : ℕ} {full : Bool} {r : Side d m (UniformExtension.width d)}
    {cfg : UniformMM.Config} {s U : ℝ}
attribute [local irreducible] Pencil.rank

noncomputable section
variable {δ : ℝ}

def factorC (D c : ℕ) (L A T V : ℝ) :=
  (D:ℝ)*(c+2+answerC A T V)*L

theorem charge_bound {A T V L : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hT : 0 < T) (hV : 0 < V)
    (_hL : 0 < L) (hl : (logarithm (capacity c m):ℝ)^3 ≤ L*(width m:ℝ)^δ)
    (hw : (w:ℝ) ≤ A*(width m:ℝ)^(599/200+δ))
    (hw' : (w':ℝ) ≤ T*(width m:ℝ)^(5/2+δ))
    (hv : (v:ℝ) ≤ V*(width m:ℝ)^(9/4+δ)) (full : Bool) (D : ℕ) :
    (charge full D (capacity c m) m w w' v:ℝ) ≤
      factorC D c L A T V*(width m:ℝ)^(exponent full (δ+δ)) := by
  have hh := answer_budget hδ hA hT hV hw hw' hv full
  have he : 2 ≤ exponent full δ := by unfold exponent;split <;> linarith
  have h₂ : 1 ≤ (width m:ℝ)^2 := one_le_pow₀ (width_one m)
  have h₃ := width_sq he m
  let x := answerW full m w w' v
  have ho : ((capacity c m+1+(m+1)^2+x:ℕ):ℝ) ≤
      (c+2+answerC A T V)*(width m:ℝ)^(exponent full δ) := by
    rw [show m+1=width m by unfold width;omega,capacity]
    push_cast
    unfold x
    linarith only [hh,h₂,h₃,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (c:ℝ) by positivity)]
  unfold charge allowance
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,factorC,
    show exponent full (δ+δ) = exponent full δ + δ by simp only [exponent,add_assoc],
    Real.rpow_add (by linarith [width_one m])]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ho (by positivity)) hl
    (by positivity) (by unfold answerC;positivity)).trans_eq (by ring)

theorem budget_bound {A E α β : ℝ} (hA : 0 < A) (hE : 0 ≤ E) (he : 2 ≤ β)
    (ht : (t:ℝ) ≤ A*(extent n p m:ℝ)^α)
    (hv : (v:ℝ) ≤ E*(width m:ℝ)^β) :
    (budget m t v:ℝ) ≤ (A+E+500) *
      ((extent n p m:ℝ)^α+(width m:ℝ)^β) := by
  have hg : packW m+3*m+40 ≤ 500*width m^2 := by
    unfold packW copyW width
    ring_nf;omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr hg
  push_cast at h
  unfold budget
  push_cast
  linarith only [h,width_sq he m,ht,hv,
    show 0 ≤ (E+500)*(extent n p m:ℝ)^α by positivity,
    show 0 ≤ A*(width m:ℝ)^β by positivity]

end
end Rank2.Dynamic
