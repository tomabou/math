import SEDC.Compute
import SEDC.ComputeDegree

/-!
# Charged evaluation of normalized frames

A row replacement computes an adjugate entry even for singular frames.
At precision one the only weight slice is the original polynomial, so
the usual sparse interpolation procedure gives its local chart.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Compute

open UCost WScaling.Polynomial WScaling.Interface WSlope.Global

variable {S : Spec} [Work S] {X : Type} {χ : X → S.I} {E : Env S χ}
    {n : X → ℕ} {s : ℕ} {B R : (x : X) → Square (n x) (S.k (χ x))}

theorem adjugate (hn : N E n) (hr : Mat E R) :
    Mat E (fun x => (R x).adjugate) := by
  intro Y σ D e i j hi hj
  simp only [Matrix.adjugate_apply]
  apply Mat.det (A := fun y => (R (σ y)).updateRow (j y) (Pi.single (i y) 1))
    _ (hn.comp e)
  intro Z τ U g a b ha hb
  simp only [Matrix.updateRow_apply, Pi.single_apply, Fin.ext_iff]
  refine UCost.F.branch (ha.eq (hj.comp g)) ?_ (hr (e.trans g) a b ha hb)
  exact UCost.F.branch (hb.eq (hi.comp g)) UCost.F.one UCost.F.zero

theorem markValue (hn : N E n) (hb : Mat E B) (hr : Mat E R) :
    UCost.F E (fun x => mark (B x) (R x)) := by
  unfold mark
  apply sumInversions hn
  intro Y σ D e i j a b hi hj ha h'
  exact ((hb e i a hi ha).mul (hb e j b hj h')).mul
    (((hr e a i ha hi).mul (hr e b j h' hj)).add
      ((hr e a j ha hj).mul (hr e b i h' hi)))

theorem normReads (hn : N E n) (hB : Mat E B) (hR : Mat E R) :
    UCost.Local.Reads E (fun x => normF (B x) (R x)) := by
  constructor
  intro Y σ D e y hy
  have hn' := hn.comp e
  let X₀ t := Xmat (n (σ t)) (y t)
  let Y₀ t := Ymat (n (σ t)) (y t)
  let R₀ t := R (σ t)
  let M t := X₀ t + Y₀ t
  let Q t := 1 + R₀ t * M t
  have hx : Mat D X₀ := firstBlock (v := y) hn' hy
  have hm : Mat D M :=
    sumMatrix (A := X₀) (M := Y₀) hx (secondBlock (v := y) hn' hy)
  have hr : Mat D R₀ := hR.comp e
  have hq : Mat D Q := sumMatrix (A := fun _ => 1) (M := fun t => R₀ t * M t)
    (Mat.one (n := n ∘ σ) (E := D)) (hr.mul hn' hm)
  have hp : Mat D (fun t => (Q t).adjugate * R₀ t) :=
    Mat.mul (A := fun t => (Q t).adjugate) (B := R₀) (adjugate (R := Q) hn' hq) hn' hr
  exact (markValue (B := fun t => B (σ t) + X₀ t) (R := fun t => (Q t).adjugate * R₀ t)
    hn' (sumMatrix (A := fun t => B (σ t)) (M := X₀) (hB.comp e) hx) hp).congr
    fun _ => (eval_normF ..).symm

/-- Initialize a sparse table by scalar evaluation at zero weight. -/
theorem initialData {m p : X → ℕ} {d : ℕ}
    {q : (x : X) → Poly (m x) (S.k (χ x))}
    {c : (x : X) → Fin (m x) → S.k (χ x)}
    (hm : N E m) (hq : UCost.Local.Reads E q)
    (hd : ∀ x i, MvPolynomial.degreeOf i (q x) ≤ d) (hc : UCost.RCost.Center E c) (s : ℕ) :
    UCost.Sparse.Data E (fun x =>
      observe s (coefficients d (c x) (current (q x) (fun _ => 0) 0 (p x)))) := by
  let T := fun x => current (q x) (fun _ => 0) 0 (p x)
  intro Y₀ σ₀ D₀ g₀
  refine UCost.Local.tableFromValues (q := T) hm
    (fun x => current_degree (hd x) _ _ _) (c := c) hc ?_ s g₀
  intro Y σ D e i hi
  constructor
  intro Z τ U h v hv
  simp only [T, WSlope.Param.current_zero, apply_ite (MvPolynomial.eval _), map_zero]
  exact UCost.F.branch ((hi.comp h).eq (.const 0)) (hq.read (e.trans h) v hv) UCost.F.zero

theorem normFrame {e : (x : X) → Block s (Fin (n x*n x + n x*n x))}
    (hn : N E n) (he : UCost.Sparse.Frame E e) (hB : Mat E B) (hR : Mat E R) :
    UCost.Local.Center E (fun x => centerPart (e x) (observe s
      (coefficients 4 0 (current (normF (B x) (R x)) (fun _ => 0) 0 1)))) := by
  apply he.center (V := fun x =>
    coefficients 4 0 (current (normF (B x) (R x)) (fun _ => 0) 0 1))
  exact initialData (p := fun _ => 1) (c := fun _ => 0) (labels hn)
    (normReads hn hB hR) (fun x => normF_degree (B x) (R x)) (fun _ _ _ => UCost.F.zero) s

end SEDC.Compute

end
