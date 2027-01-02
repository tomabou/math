import SEDC.Encoding
import WeightedEdmonds.Algorithm.Width

/-!
# Uniform scalar evaluation

Each of the four determinant calls for a marked minor uses the charged
elimination procedure, including when the matrix is singular. The four
varying indices are traversed by counted loops. Matrix entries are read
from the center by their two consecutive blocks of row-major addresses.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Compute

open UCost WScaling WScaling.Polynomial

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {n : X → ℕ}

theorem labels (hn : N E n) :
    N E (fun x => n x*n x + n x*n x) :=
  (hn.mul hn).add (hn.mul hn)

variable [Work S]
  {v : (x : X) → Fin (n x*n x + n x*n x) → S.k (χ x)}
  {A M : (x : X) → Square (n x) (S.k (χ x))}
  {i j a b : (x : X) → Fin (n x)}

theorem firstBlock (hn : N E n) (hv : UCost.RCost.Center E v) :
    Mat E (fun x => Xmat (n x) (v x)) := by
  intro Y σ D e u w hu hw
  exact hv e (fun y => xIdx (u y) (w y))
    (N.combine (hn.comp e) (i := u) (j := w) hu hw)

theorem secondBlock (hn : N E n) (hv : UCost.RCost.Center E v) :
    Mat E (fun x => Ymat (n x) (v x)) := by
  intro Y σ D e u w hu hw
  exact hv e (fun y => yIdx (u y) (w y))
    (((hn.mul hn).comp e).add (N.combine (hn.comp e) (i := u) (j := w) hu hw))

theorem sumMatrix (ha : Mat E A) (hm : Mat E M) :
    Mat E (fun x => A x + M x) :=
  fun e u w hu hw => (ha e u w hu hw).add (hm e u w hu hw)

theorem addMark (hm : Mat E M) (hi : N E (fun x => (i x).val))
    (ha : N E (fun x => (a x).val)) :
    Mat E (fun x => M x + Matrix.single (i x) (a x) 1) := by
  intro Y σ D e u w hu hw
  simp only [Matrix.add_apply, Matrix.single_apply, Fin.ext_iff]
  exact (hm e u w hu hw).add
    (UCost.F.branch (((hi.comp e).eq hu).and ((ha.comp e).eq hw))
      UCost.F.one UCost.F.zero)

theorem minor (hn : N E n) (hm : Mat E M)
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val))
    (ha : N E (fun x => (a x).val)) (hb : N E (fun x => (b x).val)) :
    UCost.F E (fun x => det₂ (M x) (i x) (j x) (a x) (b x)) := by
  let M₁ x := M x + Matrix.single (i x) (a x) 1
  let M₂ x := M x + Matrix.single (j x) (b x) 1
  let M₁₂ x := M₁ x + Matrix.single (j x) (b x) 1
  have h₁ : Mat E M₁ := addMark (M := M) (i := i) (a := a) hm hi ha
  have h₂ : Mat E M₂ := addMark (M := M) (i := j) (a := b) hm hj hb
  have h₁₂ : Mat E M₁₂ := addMark (M := M₁) (i := j) (a := b) h₁ hj hb
  exact (((hm.det hn).add (h₁.det hn)).add (h₂.det hn)).add (h₁₂.det hn)

/-- Loop over two ordered rows and two oppositely ordered columns. -/
theorem sumInversions (hn : N E n)
    {f : (x : X) → Fin (n x) → Fin (n x) → Fin (n x) → Fin (n x) → S.k (χ x)}
    (read : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i j a b : (y : Y) → Fin (n (σ y)),
        N D (fun y => (i y).val) → N D (fun y => (j y).val) →
        N D (fun y => (a y).val) → N D (fun y => (b y).val) →
        UCost.F D (fun y => f (σ y) (i y) (j y) (a y) (b y))) :
    UCost.F E (fun x => ∑ i, ∑ j, ∑ a, ∑ b,
      if i < j ∧ b < a then f x i j a b else 0) := by
  apply UCost.F.sum hn
  intro Y σ D e i hi
  apply UCost.F.sum (hn.comp e)
  intro Z τ U g j hj
  apply UCost.F.sum (hn.comp (e.trans g))
  intro W ρ V l a ha
  apply UCost.F.sum (hn.comp ((e.trans g).trans l))
  intro T π L h b hb
  have hi' := hi.comp ((g.trans l).trans h)
  have hj' := hj.comp (l.trans h)
  have ha' := ha.comp h
  have hc : B L (fun t => i (τ (ρ (π t))) < j (ρ (π t)) ∧ b t < a (π t)) :=
    (hi'.lt hj').and (hb.lt ha')
  exact UCost.F.branch hc
    (read (((e.trans g).trans l).trans h)
      (fun t => i (τ (ρ (π t)))) (fun t => j (ρ (π t))) (fun t => a (π t))
      b hi' hj' ha' hb) UCost.F.zero

theorem markedSum (hn : N E n) (ha : Mat E A) (hm : Mat E M) :
    UCost.F E (fun x => H (A x) (M x)) := by
  unfold H
  apply sumInversions hn
  intro Y σ D e i j a b hi hj h₁ h₂
  exact ((ha e i a hi h₁).mul (ha e j b hj h₂)).mul
    (minor (M := fun y => M (σ y)) (i := i) (j := j) (a := a) (b := b)
      (hn.comp e) (hm.comp e) hi hj h₁ h₂)

theorem evaluate (hn : N E n) (hv : UCost.RCost.Center E v) :
    UCost.F E (fun x => MvPolynomial.eval (v x) (SEDC.F (n x) (S.k (χ x)))) := by
  let A x := Xmat (n x) (v x)
  let B x := Ymat (n x) (v x)
  have hx : Mat E A := firstBlock (v := v) hn hv
  have hm : Mat E (fun x => A x + B x) :=
    sumMatrix (A := A) (M := B) hx (secondBlock (v := v) hn hv)
  exact ((hm.det hn).mul (markedSum (A := A) (M := fun x => A x + B x) hn hx hm)).congr
    fun _ => (eval_F _).symm

/-- The scalar evaluator works uniformly under every extension of the input. -/
theorem reads (hn : N E n) :
    UCost.Local.Reads E (fun x => SEDC.F (n x) (S.k (χ x))) := by
  constructor
  intro Y σ D e y hy
  exact evaluate (n := fun z => n (σ z)) (v := y) (hn.comp e) hy

/-- Initial slices at zero weight use the polynomial itself at degree zero. -/
theorem init_bundle (d : ℕ) (hn : N E n) :
    UFast.Bundle E (fun x => SEDC.F (n x) (S.k (χ x))) (fun _ _ => 0)
      (fun x => initial (budget (n x*n x + n x*n x) d)
        (terms (SEDC.F (n x) (S.k (χ x))))) :=
  UFast.start_bundle d (labels hn) (reads hn)

end SEDC.Compute

end
