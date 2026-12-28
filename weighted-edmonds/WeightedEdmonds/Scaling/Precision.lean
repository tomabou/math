import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Ring

/-
Multiplicative notation for Gauss values. Submultiplicativity suffices
for every comparison in the change-of-precision argument. Thus the
outer rings can themselves be polynomial rings or specialization rings.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

structure Gauge (R Γ : Type*) [CommRing R] [LinearOrderedCommGroupWithZero Γ] where
  value : R → Γ
  zero : value 0 = 0
  one : value 1 ≤ 1
  neg : ∀ a, value (-a) = value a
  add : ∀ a b, value (a+b) ≤ max (value a) (value b)
  mul : ∀ a b, value (a*b) ≤ value a * value b

namespace Gauge

variable {R S Γ I J : Type*} [CommRing R] [CommRing S] [LinearOrderedCommGroupWithZero Γ]
    (v : Gauge R Γ)

instance : CoeFun (Gauge R Γ) (fun _ => R → Γ) := ⟨Gauge.value⟩

def ofVal (ν : Valuation R Γ) : Gauge R Γ :=
  ⟨ν,ν.map_zero,ν.map_one.le,ν.map_neg,ν.map_add,fun x y => (ν.map_mul x y).le⟩

@[simp] theorem ofVal_apply (ν : Valuation R Γ) (x : R) : ofVal ν x = ν x := rfl

theorem sum_le {c : Γ} (s : Finset I) (f : I → R)
    (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,v.zero]; exact zero_le'
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (v.add _ _).trans
    simp only [Finset.forall_mem_insert] at h
    exact max_le h.1 (ih h.2)

theorem mul_bound {x y : R} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) :
    v (x*y) ≤ a*b :=
  (v.mul _ _).trans (mul_le_mul' hx hy)

theorem imul {x y : R} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x*y) ≤ 1 := by
  simpa only [one_mul] using v.mul_bound hx hy

theorem iadd {x y : R} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x+y) ≤ 1 :=
  (v.add _ _).trans (max_le hx hy)

theorem ipow {x : R} (hx : v x ≤ 1) (j : ℕ) : v (x^j) ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact v.one
  | succ j ih => rw [pow_succ]; exact v.imul ih hx

theorem iprod (s : Finset I) (f : I → R) (h : ∀ i ∈ s, v (f i) ≤ 1) :
    v (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact v.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact v.imul h.1 (ih h.2)

def gauss (p : MvPolynomial I R) : Γ :=
  p.support.sup (fun m => v (coeff m p))

theorem coeff_le (p : MvPolynomial I R) (m : I →₀ ℕ) : v (coeff m p) ≤ v.gauss p := by
  by_cases hm : m ∈ p.support
  · exact Finset.le_sup (f := fun m => v (coeff m p)) hm
  · rw [notMem_support_iff.mp hm,v.zero]; exact zero_le'

theorem gauss_le {p : MvPolynomial I R} {c : Γ} :
    v.gauss p ≤ c ↔ ∀ m, v (coeff m p) ≤ c :=
  ⟨fun h _ => (v.coeff_le _ _).trans h,fun h => Finset.sup_le (fun m _ => h m)⟩

theorem gauss_eq {p : MvPolynomial I R} {w : Gauge S Γ} {q : MvPolynomial I S}
    (h : ∀ m, v (coeff m p) = w (coeff m q)) : v.gauss p = w.gauss q :=
  le_antisymm
    (v.gauss_le.mpr (fun m => (h m).le.trans (w.coeff_le _ _)))
    (w.gauss_le.mpr (fun m => (h m).ge.trans (v.coeff_le _ _)))

theorem gauss_C (x : R) : v.gauss (C x : MvPolynomial I R) = v x := by
  classical
  apply le_antisymm
  · apply v.gauss_le.mpr
    intro m
    rw [coeff_C]
    split
    · exact le_rfl
    · rw [v.zero]; exact zero_le'
  · have h := v.coeff_le (C x : MvPolynomial I R) 0
    rw [coeff_C,if_pos rfl] at h
    exact h

theorem gauss_X (i : I) : v.gauss (X i) ≤ 1 := by
  classical
  apply v.gauss_le.mpr
  intro m
  rw [coeff_X']
  split
  · exact v.one
  · rw [v.zero]; exact zero_le'

theorem gauss_add (p q : MvPolynomial I R) :
    v.gauss (p+q) ≤ max (v.gauss p) (v.gauss q) := by
  apply v.gauss_le.mpr
  intro m
  rw [coeff_add]
  exact (v.add _ _).trans (max_le_max (v.coeff_le _ _) (v.coeff_le _ _))

theorem gauss_mul (p q : MvPolynomial I R) :
    v.gauss (p*q) ≤ v.gauss p * v.gauss q := by
  classical
  apply v.gauss_le.mpr
  intro m
  rw [coeff_mul]
  exact v.sum_le _ _ fun _ _ => v.mul_bound (v.coeff_le _ _) (v.coeff_le _ _)

def poly (I : Type*) : Gauge (MvPolynomial I R) Γ where
  value := v.gauss
  zero := by rw [← map_zero C,v.gauss_C,v.zero]
  one := by rw [← map_one C,v.gauss_C]; exact v.one
  neg := fun p => v.gauss_eq (fun m => by rw [coeff_neg,v.neg])
  add := v.gauss_add
  mul := v.gauss_mul

theorem poly_apply (p : MvPolynomial I R) : v.poly I p = v.gauss p := rfl

end Gauge
end WScaling.Change

end

/-
Polynomial evaluation in the integral ball and invariance of the
coefficient maximum under integral translations. The translation can
depend polynomially on any number of additional indeterminates.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {R S Γ I J : Type*} [CommRing R] [CommRing S] [LinearOrderedCommGroupWithZero Γ]

def shift (z : I → R) : MvPolynomial I R →+* MvPolynomial I R :=
  eval₂Hom C (fun i => X i + C (z i))

theorem shift_C (z : I → R) (x : R) : shift z (C x) = C x := eval₂Hom_C _ _ _
theorem shift_X (z : I → R) (i : I) : shift z (X i) = X i + C (z i) := eval₂Hom_X' _ _ _

theorem shift_neg (z : I → R) (p : MvPolynomial I R) :
    shift (-z) (shift z p) = p := by
  have he : (shift (-z)).comp (shift z) = RingHom.id (MvPolynomial I R) := by
    ext
    · simp only [RingHom.comp_apply,shift_C,RingHom.id_apply]
    · simp [shift_X,shift_C]
  exact DFunLike.congr_fun he p

namespace Gauge
variable (v : Gauge R Γ)

theorem map_eq (f : R →+* S) (w : Gauge S Γ) (hf : ∀ a, w (f a) = v a)
    (p : MvPolynomial I R) : w.gauss (MvPolynomial.map f p) = v.gauss p := by
  apply w.gauss_eq
  intro m
  rw [coeff_map,hf]

theorem map_C_eq (p : MvPolynomial I R) :
    (v.poly J).gauss (MvPolynomial.map C p) = v.gauss p :=
  v.map_eq C (v.poly J) v.gauss_C p

theorem eval_le (w : Gauge S Γ) (f : R →+* S) (hf : ∀ a, w (f a) ≤ v a)
    {z : I → S} (hz : ∀ i, w (z i) ≤ 1) (p : MvPolynomial I R) :
    w (eval₂Hom f z p) ≤ v.gauss p := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply w.sum_le
  intro m _
  rw [eval₂Hom_monomial,Finsupp.prod]
  have h : w (∏ i ∈ m.support, z i ^ m i) ≤ 1 :=
    w.iprod _ _ (fun i _ => w.ipow (hz i) _)
  exact (w.mul_bound ((hf _).trans (v.coeff_le p m)) h).trans (mul_one _).le

theorem eval_integral {f : S →+* R} (hf : ∀ a, v (f a) ≤ 1)
    {z : I → R} (hz : ∀ i, v (z i) ≤ 1) (p : MvPolynomial I S) :
    v (eval₂Hom f z p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact hf _
  | add p q hp hq => rw [map_add]; exact v.iadd hp hq
  | mul_X p i hp => rw [map_mul,eval₂Hom_X']; exact v.imul hp (hz _)

theorem shift_le {z : I → R} (h : ∀ i, v (z i) ≤ 1) (p : MvPolynomial I R) :
    v.gauss (shift z p) ≤ v.gauss p := by
  apply v.eval_le (v.poly I) C (fun x => (v.gauss_C x).le)
  intro i
  exact (v.poly I).iadd (v.gauss_X i) ((v.gauss_C _).le.trans (h i))

theorem shift_eq {z : I → R} (h : ∀ i, v (z i) ≤ 1) (p : MvPolynomial I R) :
    v.gauss (shift z p) = v.gauss p := by
  apply le_antisymm (v.shift_le h p)
  have hn : ∀ i, v ((-z) i) ≤ 1 := fun i => by rw [Pi.neg_apply,v.neg]; exact h i
  simpa only [shift_neg] using v.shift_le hn (shift z p)

theorem shifted_eq {z : I → MvPolynomial J R} (h : ∀ i, v.gauss (z i) ≤ 1)
    (p : MvPolynomial I R) :
    (v.poly J).gauss (shift z (MvPolynomial.map C p)) = v.gauss p :=
  ((v.poly J).shift_eq h _).trans (v.map_C_eq p)

end Gauge
end WScaling.Change

end

/-
Gauss values of a noisy tuple. Scalar tests are arbitrary polynomials
over K. Two charts may take their values in entirely different rings,
as long as their coefficient values are comparable in Γ.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {A K R S Γ I J : Type*} [CommRing A] [CommRing K] [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ]

def noise (φ : K →+* R) (y : I → R) (t : K) :
    MvPolynomial I K →+* MvPolynomial I R :=
  eval₂Hom (C.comp φ) (fun i => C (y i) + C (φ t) * X i)

theorem noise_C (φ : K →+* R) (y : I → R) (t a : K) :
    noise φ y t (C a) = C (φ a) := eval₂Hom_C _ _ _

theorem noise_X (φ : K →+* R) (y : I → R) (t : K) (i : I) :
    noise φ y t (X i) = C (y i) + C (φ t) * X i := eval₂Hom_X' _ _ _

theorem noise_zero (φ : K →+* R) (y : I → R) (t : K) (p : MvPolynomial I K) :
    coeff 0 (noise φ y t p) = eval₂Hom φ y p := by
  have he : constantCoeff.comp (noise φ y t) = eval₂Hom φ y := by
    ext
    · simp [noise_C]
    · simp [noise_X]
  rw [← constantCoeff_eq]
  exact DFunLike.congr_fun he p

def disc (v : Gauge R Γ) (φ : K →+* R) (y : I → R) (t : K) (p : MvPolynomial I K) :=
  v.gauss (noise φ y t p)

def Matches (v : Gauge R Γ) (φ : K →+* R) (y : I → R)
    (w : Gauge S Γ) (ψ : K →+* S) (z : I → S) (t : K) : Prop :=
  ∀ p, disc v φ y t p = disc w ψ z t p

variable {v : Gauge R Γ} {φ : K →+* R} {y : I → R} {t : K}

/-- Every integral polynomial changes by t times an integral polynomial
when its arguments change by t times independent variables. -/
theorem noise_remainder (ι : A →+* K)
    (hι : ∀ x, v (φ (ι x)) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (ht : v (φ t) ≤ 1)
    (p : MvPolynomial I A) :
    ∃ q : MvPolynomial I R, v.gauss q ≤ 1 ∧
      noise φ y t (MvPolynomial.map ι p) =
        C (eval₂Hom φ y (MvPolynomial.map ι p)) + C (φ t) * q := by
  have he (f : MvPolynomial I A) : v (eval₂Hom φ y (MvPolynomial.map ι f)) ≤ 1 := by
    have hm : (eval₂Hom φ y).comp (MvPolynomial.map ι) = eval₂Hom (φ.comp ι) y := by
      ext <;> simp
    rw [← RingHom.comp_apply,hm]
    exact v.eval_integral hι hy _
  let g := v.poly I
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_,?_⟩
    · change g 0 ≤ 1
      rw [g.zero]; exact zero_le'
    · simp [noise_C]
  | add a b ha hb =>
    obtain ⟨q,hq,hqa⟩ := ha
    obtain ⟨r,hr,hrb⟩ := hb
    refine ⟨q+r,g.iadd hq hr,?_⟩
    simp only [map_add,hqa,hrb]
    ring
  | mul_X a i ha =>
    obtain ⟨q,hq,hqa⟩ := ha
    let b := eval₂Hom φ y (MvPolynomial.map ι a)
    have hb : g (C b) ≤ 1 := (v.gauss_C b).le.trans (he a)
    have hi : g (X i) ≤ 1 := v.gauss_X i
    have hh : g (C (y i)) ≤ 1 := (v.gauss_C _).le.trans (hy i)
    have htp : g (C (φ t)) ≤ 1 := (v.gauss_C _).le.trans ht
    refine ⟨C b * X i + q * (C (y i) + C (φ t) * X i),
      g.iadd (g.imul hb hi) (g.imul hq (g.iadd hh (g.imul htp hi))),?_⟩
    simp only [map_mul,MvPolynomial.map_X,noise_X,eval₂Hom_X',hqa,b]
    ring

/-- One equation per component suffices to identify the entire noisy
composition with a translation independent of the new noise variables. -/
theorem compose_shift (φ : K →+* R) (y : I → R) (t s : K) (F : J → MvPolynomial I K)
    (y' : J → R) (D : J → MvPolynomial I R)
    (h : ∀ j, noise φ y t (F j) = C (y' j) + C (φ s) * D j)
    (f : MvPolynomial J K) :
    MvPolynomial.map (noise φ y t) (noise C F s f) =
      shift D (MvPolynomial.map C (noise φ y' s f)) := by
  have he : (MvPolynomial.map (noise φ y t)).comp (noise C F s) =
      (shift D).comp ((MvPolynomial.map C).comp (noise φ y' s)) := by
    apply MvPolynomial.ringHom_ext <;> intro x
    · simp [noise_C,shift_C]
    · simp only [RingHom.comp_apply,noise_X,map_add,map_mul,map_C,map_X,
        noise_C,shift_X,shift_C,h]
      ring
  exact DFunLike.congr_fun he f

theorem compose_value (v : Gauge R Γ) (φ : K →+* R) (y : I → R) (t s : K)
    (F : J → MvPolynomial I K) (y' : J → R)
    (h : ∀ j, ∃ D : MvPolynomial I R, v.gauss D ≤ 1 ∧
      noise φ y t (F j) = C (y' j) + C (φ s) * D) (f : MvPolynomial J K) :
    (v.poly I).gauss (MvPolynomial.map (noise φ y t) (noise C F s f)) =
      disc v φ y' s f := by
  choose D hD hD' using h
  rw [compose_shift _ _ _ _ _ y' D hD']
  exact v.shifted_eq hD _

end WScaling.Change

end

/-
Exact transfer of every scalar test through an integral polynomial
map, a common normalization c, and a change of noise precision.
In multiplicative notation the relation is c*t = s*δ with δ integral.
For the main theorem take t = T^P, c = T^(-a), s = T^(P-a), δ = 1.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {A K R S Γ I J : Type*} [CommRing A] [CommRing K] [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Gauge R Γ} {φ : K →+* R} {y : I → R} {t s c δ : K}
    {w : Gauge S Γ} {ψ : K →+* S} {z : I → S}

theorem Matches.symm (h : Matches v φ y w ψ z t) : Matches w ψ z v φ y t :=
  fun p => (h p).symm

theorem Matches.outer (h : Matches v φ y w ψ z t)
    (f : MvPolynomial J (MvPolynomial I K)) :
    (v.poly I).gauss (MvPolynomial.map (noise φ y t) f) =
    (w.poly I).gauss (MvPolynomial.map (noise ψ z t) f) := by
  apply Gauge.gauss_eq
  intro m
  rw [coeff_map,coeff_map]
  exact h _

/-- Test equality is transported once each perturbed coordinate is the
desired new coordinate up to an integral multiple of the new radius. -/
theorem Matches.push (h : Matches v φ y w ψ z t) (F : J → MvPolynomial I K)
    {y' : J → R} {z' : J → S}
    (hy : ∀ j, ∃ D : MvPolynomial I R, v.gauss D ≤ 1 ∧
      noise φ y t (F j) = C (y' j) + C (φ s) * D)
    (hz : ∀ j, ∃ D : MvPolynomial I S, w.gauss D ≤ 1 ∧
      noise ψ z t (F j) = C (z' j) + C (ψ s) * D) :
    Matches v φ y' w ψ z' s := by
  intro p
  rw [← compose_value v φ y t s F y' hy,← compose_value w ψ z t s F z' hz]
  exact h.outer _

/-- Passing to a coarser precision requires no integrality of the basepoint. -/
theorem Matches.coarser (h : Matches v φ y w ψ z t)
    (he : t = s*δ) (hv : v (φ δ) ≤ 1) (hw : w (ψ δ) ≤ 1) :
    Matches v φ y w ψ z s := by
  apply h.push X
  · intro i
    refine ⟨C (φ δ) * X i,(v.poly I).imul ((v.gauss_C _).le.trans hv) (v.gauss_X i),?_⟩
    rw [noise_X,he,map_mul,map_mul,mul_assoc]
  · intro i
    refine ⟨C (ψ δ) * X i,(w.poly I).imul ((w.gauss_C _).le.trans hw) (w.gauss_X i),?_⟩
    rw [noise_X,he,map_mul,map_mul,mul_assoc]

def normalized (ι : A →+* K) (F : J → MvPolynomial I A)
    (φ : K →+* R) (y : I → R) (c : K) (j : J) :=
  φ c * eval₂Hom (φ.comp ι) y (F j)

theorem normalized_remainder (ι : A →+* K) (F : J → MvPolynomial I A)
    (hι : ∀ x, v (φ (ι x)) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (ht : v (φ t) ≤ 1)
    (he : c*t = s*δ) (hv : v (φ δ) ≤ 1) (j : J) :
    ∃ D : MvPolynomial I R, v.gauss D ≤ 1 ∧
      noise φ y t (C c * MvPolynomial.map ι (F j)) =
        C (normalized ι F φ y c j) + C (φ s) * D := by
  obtain ⟨q,hq,heq⟩ := noise_remainder ι hι hy ht (F j)
  refine ⟨C (φ δ)*q,(v.poly I).imul ((v.gauss_C _).le.trans hv) hq,?_⟩
  have hm : (eval₂Hom φ y).comp (MvPolynomial.map ι) = eval₂Hom (φ.comp ι) y := by
    ext <;> simp
  rw [map_mul,noise_C,heq,← RingHom.comp_apply (eval₂Hom φ y),hm,
    mul_add,← mul_assoc,← map_mul C,normalized,map_mul]
  have hh : C (φ c) * C (φ t) = (C (φ s) * C (φ δ) : MvPolynomial I R) := by
    rw [← map_mul,← map_mul,← map_mul,he,map_mul,map_mul]
  rw [hh,mul_assoc]

theorem Matches.rescale (h : Matches v φ y w ψ z t)
    (ι : A →+* K) (F : J → MvPolynomial I A)
    (hι : ∀ x, v (φ (ι x)) ≤ 1) (hι' : ∀ x, w (ψ (ι x)) ≤ 1)
    (hy : ∀ i, v (y i) ≤ 1) (hz : ∀ i, w (z i) ≤ 1)
    (ht : v (φ t) ≤ 1) (ht' : w (ψ t) ≤ 1)
    (he : c*t = s*δ) (hv : v (φ δ) ≤ 1) (hw : w (ψ δ) ≤ 1) :
    Matches v φ (normalized ι F φ y c) w ψ (normalized ι F ψ z c) s :=
  h.push (fun j => C c * MvPolynomial.map ι (F j))
    (normalized_remainder ι F hι hy ht he hv)
    (normalized_remainder ι F hι' hz ht' he hw)

/-- Exact equality, even when the map is nonlinear or inseparable. -/
theorem Matches.exact (h : Matches v φ y w ψ z t)
    (ι : A →+* K) (F : J → MvPolynomial I A) (c : K)
    (hι : ∀ x, v (φ (ι x)) ≤ 1) (hι' : ∀ x, w (ψ (ι x)) ≤ 1)
    (hy : ∀ i, v (y i) ≤ 1) (hz : ∀ i, w (z i) ≤ 1)
    (ht : v (φ t) ≤ 1) (ht' : w (ψ t) ≤ 1) :
    Matches v φ (normalized ι F φ y c) w ψ (normalized ι F ψ z c) (c*t) :=
  h.rescale ι F hι hι' hy hz ht ht' (mul_one (c*t)).symm
    (by rw [map_one]; exact v.one) (by rw [map_one]; exact w.one)

end WScaling.Change

end

/-
If an integral scalar expression has value strictly above the noise
radius (smaller additive order), its value is detected exactly.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {A K R S Γ I J : Type*} [CommRing A] [CommRing K] [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Gauge R Γ} {φ : K →+* R} {y : I → R} {t s c δ : K}
    {w : Gauge S Γ} {ψ : K →+* S} {z : I → S}

theorem eval_le_disc (v : Gauge R Γ) (φ : K →+* R) (y : I → R) (t : K)
    (p : MvPolynomial I K) : v (eval₂Hom φ y p) ≤ disc v φ y t p := by
  rw [← noise_zero φ y t p]
  exact v.coeff_le _ _

theorem Matches.coordinate (h : Matches v φ y w ψ z t)
    (i : I) (ht : v (φ t) < v (y i)) (ht' : w (ψ t) < v (y i)) :
    v (y i) = w (z i) := by
  have hv := eval_le_disc v φ y t (X i)
  have hw := eval_le_disc w ψ z t (X i)
  rw [eval₂Hom_X',h _,disc,noise_X] at hv
  rw [eval₂Hom_X',← h _,disc,noise_X] at hw
  apply le_antisymm
  · have he := hv.trans (w.gauss_add _ _)
    rw [w.gauss_C] at he
    have hm := w.gauss_mul (C (ψ t)) (X i)
    rw [w.gauss_C] at hm
    exact (le_max_iff.mp he).resolve_right
      (lt_of_le_of_lt (hm.trans ((mul_le_mul' le_rfl (w.gauss_X i)).trans
        (mul_one _).le)) ht').not_ge
  · apply hw.trans
    apply (v.gauss_add _ _).trans
    rw [v.gauss_C]
    apply max_le le_rfl
    apply (v.gauss_mul _ _).trans
    rw [v.gauss_C]
    exact ((mul_le_mul' le_rfl (v.gauss_X i)).trans (mul_one _).le).trans ht.le

end WScaling.Change

end

/-
The two presentations of independent noise are isometric. We place
chart variables first, allowing direct comparison with WNoisy.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K Γ U I : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ]

def flat (K U I : Type*) [CommRing K] :
    MvPolynomial I (MvPolynomial U K) →+* MvPolynomial (U ⊕ I) K :=
  eval₂Hom (rename Sum.inl).toRingHom (X ∘ Sum.inr)

def unflat (K U I : Type*) [CommRing K] :
    MvPolynomial (U ⊕ I) K →+* MvPolynomial I (MvPolynomial U K) :=
  eval₂Hom (C.comp C) (Sum.elim (C ∘ X) X)

theorem flat_C (p : MvPolynomial U K) :
    flat K U I (C p) = rename Sum.inl p := eval₂Hom_C _ _ _

theorem flat_X (i : I) : flat K U I (X i) = X (Sum.inr i) := eval₂Hom_X' _ _ _

theorem unflat_C (c : K) : unflat K U I (C c) = C (C c) := eval₂Hom_C _ _ _

theorem unflat_Xl (j : U) : unflat K U I (X (Sum.inl j)) = C (X j) := eval₂Hom_X' _ _ _

theorem unflat_Xr (i : I) : unflat K U I (X (Sum.inr i)) = X i := eval₂Hom_X' _ _ _

theorem unflat_left (p : MvPolynomial U K) : unflat K U I (rename Sum.inl p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,unflat_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,rename_X,unflat_Xl,map_mul]

theorem unflat_flat (p : MvPolynomial I (MvPolynomial U K)) :
    unflat K U I (flat K U I p) = p := by
  have he : (unflat K U I).comp (flat K U I) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro a
    · rw [RingHom.comp_apply,flat_C,unflat_left,RingHom.id_apply]
    · rw [RingHom.comp_apply,flat_X,unflat_Xr,RingHom.id_apply]
  exact DFunLike.congr_fun he p

theorem Gauge.rename_le {V : Type*} (u : Gauge K Γ) (f : U → V) (p : MvPolynomial U K) :
    u.gauss (rename f p) ≤ u.gauss p := by
  exact u.eval_le (u.poly V) C (fun c => (u.gauss_C c).le)
    (fun j => u.gauss_X (f j)) p

theorem Gauge.flat_eq (u : Gauge K Γ) (p : MvPolynomial I (MvPolynomial U K)) :
    u.gauss (flat K U I p) = (u.poly U).gauss p := by
  apply le_antisymm
  · exact (u.poly U).eval_le (u.poly (U ⊕ I)) (rename Sum.inl).toRingHom
      (fun c => u.rename_le _ c) (fun j => u.gauss_X (Sum.inr j)) p
  · have he (q : MvPolynomial (U ⊕ I) K) :
        (u.poly U).gauss (unflat K U I q) ≤ u.gauss q := by
      apply u.eval_le ((u.poly U).poly I)
      · intro x
        rw [RingHom.comp_apply,Gauge.poly_apply,Gauge.gauss_C,
          Gauge.poly_apply,Gauge.gauss_C]
      · intro j
        cases j with
        | inl a => exact ((u.poly U).gauss_C _).le.trans (u.gauss_X a)
        | inr b => exact (u.poly U).gauss_X b
    simpa only [unflat_flat] using he (flat K U I p)

theorem flat_noise (Y : I → MvPolynomial U K) (t : K) (f : MvPolynomial I K) :
    flat K U I (noise C Y t f) =
    aeval (fun i => rename Sum.inl (Y i) + C t * X (Sum.inr i)) f := by
  have he : (flat K U I).comp (noise C Y t) =
      (aeval (fun i => rename Sum.inl (Y i) + C t * X (Sum.inr i))).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro x
    · simp [noise_C,flat_C]
    · simp [noise_X,flat_C,flat_X]
  exact DFunLike.congr_fun he f

end WScaling.Change

end

/-
Coefficient rows of polynomial vectors, allowing an arbitrary (even
infinite) index set of tests T. Integral changes of variables expand each
row into a finite linear combination of the original rows.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {R S Γ I T D : Type*} [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ] [Fintype D] [DecidableEq D]

abbrev Table (T D I R : Type*) [CommRing R] := T → D → MvPolynomial I R
abbrev Choice (T D I : Type*) := D → T × (I →₀ ℕ)

def rows (M : Table T D I R) (a : Choice T D I) : Matrix D D R :=
  Matrix.of (fun i j => coeff (a i).2 (M (a i).1 j))

def minor (M : Table T D I R) (a : Choice T D I) : R := (rows M a).det

def onCoeffs (ρ : R →+* S) (M : Table T D I R) : Table T D I S :=
  fun i j => MvPolynomial.map ρ (M i j)

def translate (r : I → R) (M : Table T D I R) : Table T D I R :=
  fun i j => shift r (M i j)

omit [Fintype D] [DecidableEq D] in
theorem translate_neg (r : I → R) (M : Table T D I R) :
    translate (-r) (translate r M) = M := by
  funext i j
  exact shift_neg r _

theorem minor_map (ρ : R →+* S) (M : Table T D I R) (a : Choice T D I) :
    minor (onCoeffs ρ M) a = ρ (minor M a) := by
  rw [minor,minor,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact coeff_map _ _ _

/-- Integrality for coefficient rows of translated monomials. -/
theorem translate_entry (v : Gauge R Γ) {r : I → R} (hr : ∀ i, v (r i) ≤ 1)
    (m k : I →₀ ℕ) : v (coeff m (shift r (monomial k 1))) ≤ 1 := by
  classical
  apply (v.coeff_le _ _).trans
  rw [v.shift_eq hr]
  apply v.gauss_le.mpr
  intro a
  rw [coeff_monomial]
  split
  · exact v.one
  · rw [v.zero]; exact zero_le'

theorem translate_expansion (r : I → R) (m : I →₀ ℕ)
    (p : MvPolynomial I R) (s : Finset (I →₀ ℕ)) (hs : p.support ⊆ s) :
    coeff m (shift r p) =
      ∑ k ∈ s, coeff m (shift r (monomial k 1)) * coeff k p := by
  classical
  rw [← Finset.sum_subset hs (fun k _ hk => by rw [notMem_support_iff.mp hk,mul_zero])]
  conv_lhs => rw [p.as_sum,map_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : monomial k (coeff k p) = C (coeff k p) * monomial k 1 := by
    rw [C_mul_monomial,mul_one]
  rw [h,map_mul,shift_C,coeff_C_mul,mul_comm]

def pool (M : Table T D I R) (a : Choice T D I) (i : D) : Finset (I →₀ ℕ) := by
  classical
  exact Finset.univ.biUnion (fun j => (M (a i).1 j).support)

omit [DecidableEq D] in
theorem pool_contains (M : Table T D I R) (a : Choice T D I) (i j : D) :
    (M (a i).1 j).support ⊆ pool M a i := by
  classical
  intro k hk
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hk⟩

omit [DecidableEq D] in
theorem translate_row (r : I → R) (M : Table T D I R) (a : Choice T D I) (i : D) :
    rows (translate r M) a i = ∑ k ∈ pool M a i,
      coeff (a i).2 (shift r (monomial k 1)) • (fun j => coeff k (M (a i).1 j)) := by
  funext j
  rw [Finset.sum_apply]
  exact translate_expansion _ _ _ _ (pool_contains M a i j)

end WScaling.Change

end

/-
The integral signed change. For a scale s choose integral q,r with
q = r*s. The old displacement on the changing axis equals
s*(x + y) - x. Its numerator q*(x + y) - r*x has integral
coefficients, and multiplying by r^d clears all powers of the
denominator when the individual degree is at most d.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {A R S I J M : Type*} [CommRing A] [CommRing R] [CommRing S]

def mask (ρ : I → Option J) (i : I) : MvPolynomial J R :=
  match ρ i with
  | none => 0
  | some j => X j

theorem map_mask (f : R →+* S) (ρ : I → Option J) (i : I) :
    MvPolynomial.map f (mask ρ i) = mask ρ i := by
  unfold mask
  cases ρ i <;> simp

variable [DecidableEq I]

def displacement (i : I) (q r : R) (x : I → R) (ρ : I → Option J) (j : I) :
    MvPolynomial J R :=
  if j = i then C q * (C (x i) + mask ρ i) - C r * C (x i) else mask ρ j

theorem map_displacement (f : R →+* S) (i : I) (q r : R) (x : I → R)
    (ρ : I → Option J) (j : I) :
    MvPolynomial.map f (displacement i q r x ρ j) =
      displacement i (f q) (f r) (f ∘ x) ρ j := by
  unfold displacement
  split <;> simp only [map_sub,map_add,map_mul,map_C,map_mask,Function.comp_apply]

theorem displacement_scale (i : I) (q r s : R) (x : I → R) (ρ : I → Option J)
    (he : q = r*s) (j : I) :
    displacement i q r x ρ j =
    (if j = i then C r else 1) * displacement i s 1 x ρ j := by
  unfold displacement
  split
  · rw [he,map_mul,map_one]
    ring
  · rw [one_mul]

variable [Fintype I]

theorem displacement_denominator (i : I) (r : R) (a : I →₀ ℕ) :
    (∏ j, (if j = i then r else 1) ^ a j) = r ^ a i := by
  have he (j : I) : (if j = i then r else 1) ^ a j = if j = i then r ^ a j else 1 := by
    split <;> simp
  simp_rw [he]
  rw [Finset.prod_ite_eq',if_pos (Finset.mem_univ _)]

theorem displacement_product (i : I) (q r s : R) (x : I → R) (ρ : I → Option J)
    (he : q = r*s) (d : ℕ) (a : I →₀ ℕ) (ha : a i ≤ d) :
    C (r ^ (d - a i)) * ∏ j, displacement i q r x ρ j ^ a j =
      C (r ^ d) * ∏ j, displacement i s 1 x ρ j ^ a j := by
  simp_rw [displacement_scale i q r s x ρ he,mul_pow]
  rw [Finset.prod_mul_distrib,displacement_denominator,← mul_assoc,
    map_pow,← pow_add,Nat.sub_add_cancel ha,map_pow]

omit [DecidableEq I] in
/-- Expand a polynomial in any given finite list containing its support. -/
theorem eval_box (B : Finset (I →₀ ℕ)) (p : MvPolynomial I R)
    (hp : p.support ⊆ B) (f : R →+* S) (z : I → S) :
    eval₂Hom f z p = ∑ a : B, f (coeff a.val p) * ∏ j, z j ^ a.val j := by
  classical
  rw [Finset.sum_coe_sort B (fun a => f (coeff a p) * ∏ j, z j ^ a j)]
  rw [← Finset.sum_subset hp (fun a _ h => by rw [notMem_support_iff.mp h,map_zero,zero_mul])]
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

end WScaling.Change

end

/-
Maximal minors and integral translations. The proof expands the
determinant by rows. We preserve every lower threshold in Γ, with no
hypothesis on the matrix or the residue characteristic.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {R S Γ I T D : Type*} [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ] [Fintype D] [DecidableEq D]

theorem Gauge.sum_lt (v : Gauge R Γ) {c : Γ} (hc : 0 < c) (s : Finset I) (f : I → R)
    (h : ∀ i ∈ s, v (f i) < c) : v (∑ i ∈ s, f i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,v.zero]; exact hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply lt_of_le_of_lt (v.add _ _)
    simp only [Finset.forall_mem_insert] at h
    exact max_lt_iff.mpr ⟨h.1,ih h.2⟩

theorem minor_formula (r : I → R) (M : Table T D I R) (a : Choice T D I) :
    minor (translate r M) a =
    ∑ k ∈ Fintype.piFinset (pool M a),
      (∏ i, coeff (a i).2 (shift r (monomial (k i) 1))) *
        minor M (fun i => ((a i).1,k i)) := by
  let f := (Matrix.detRowAlternating (n := D) (R := R)).toMultilinearMap
  let c : D → (I →₀ ℕ) → R := fun i k => coeff (a i).2 (shift r (monomial k 1))
  let b : D → (I →₀ ℕ) → (D → R) := fun i k j => coeff k (M (a i).1 j)
  let g : D → (I →₀ ℕ) → (D → R) := fun i k => c i k • b i k
  have he : (fun i => rows (translate r M) a i) = (fun i => ∑ k ∈ pool M a i, g i k) :=
    funext (translate_row r M a)
  change f (fun i => rows (translate r M) a i) = _
  rw [he,f.map_sum_finset g (pool M a)]
  apply Finset.sum_congr rfl
  intro k _
  exact f.map_smul_univ (fun i => c i (k i)) (fun i => b i (k i))

def MinorAt (v : Gauge R Γ) (M : Table T D I R) (c : Γ) : Prop :=
  ∃ a, c ≤ v (minor M a)

theorem MinorAt.of_shift {v : Gauge R Γ} {M : Table T D I R} {r : I → R} {c : Γ}
    (h : MinorAt v (translate r M) c) (hr : ∀ i, v (r i) ≤ 1) : MinorAt v M c := by
  obtain ⟨a,ha⟩ := h
  by_contra hno
  have hs : ∀ b, v (minor M b) < c := fun b =>
    lt_of_not_ge (fun h => hno ⟨b,h⟩)
  have hc : 0 < c := lt_of_le_of_lt zero_le' (hs a)
  rw [minor_formula] at ha
  apply ha.not_gt
  apply v.sum_lt hc
  intro k _
  have hp := v.iprod Finset.univ
    (fun i => coeff (a i).2 (shift r (monomial (k i) 1)))
    (fun i _ => translate_entry v hr _ _)
  apply lt_of_le_of_lt (v.mul _ _)
  exact lt_of_le_of_lt ((mul_le_mul' hp le_rfl).trans (one_mul _).le) (hs _)

theorem minor_shift (v : Gauge R Γ) (M : Table T D I R) {r : I → R} (c : Γ)
    (hr : ∀ i, v (r i) ≤ 1) :
    MinorAt v (translate r M) c ↔ MinorAt v M c := by
  refine ⟨fun h => h.of_shift hr,fun h => ?_⟩
  have hn : ∀ i, v ((-r) i) ≤ 1 := fun i => by rw [Pi.neg_apply,v.neg]; exact hr i
  exact MinorAt.of_shift (by rw [translate_neg]; exact h) hn

theorem minor_embedded (v : Gauge R Γ) (M : Table T D I R) (w : Gauge S Γ)
    (ρ : R →+* S) (h : ∀ a, w (ρ a) = v a) (c : Γ) :
    MinorAt w (onCoeffs ρ M) c ↔ MinorAt v M c := by
  simp only [MinorAt,minor_map,h]

end WScaling.Change

end
