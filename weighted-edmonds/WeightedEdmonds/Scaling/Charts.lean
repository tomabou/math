import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Valuation.Integers
import WeightedEdmonds.Scaling.Precision

/-
A square row minor detects independence of a finite family of columns,
even with infinitely many available rows. A basis of the row span
is finite because D is finite.
-/

noncomputable section
namespace WScaling.Change

variable {k J D : Type*} [Field k] [Fintype D] [DecidableEq D]

theorem independent_iff_picked (M : Matrix J D k) :
    LinearIndependent k M.col ↔ ∃ a : D → J, (M.submatrix a id).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨E,b,_,hsp,hli⟩ := exists_linearIndependent' k M.row
    haveI : Finite E := hli.finite
    letI := Fintype.ofFinite E
    have hcol : LinearIndependent k (M.submatrix b id).col := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      have hzero (x : D → k) (hx : x ∈ Submodule.span k (Set.range (M.row ∘ b))) :
          (∑ j, c j * x j) = 0 := by
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i,rfl⟩ := hx
          simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
            Matrix.row,Matrix.col,Matrix.transpose_apply,Matrix.submatrix_apply,
            Function.comp_apply,id_eq] using congrFun hc i
        | zero => simp
        | add x y _ _ hx hy =>
          simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx,hy,add_zero]
        | smul c x _ hx =>
          simp only [Pi.smul_apply,smul_eq_mul]
          simp_rw [mul_left_comm _ c,← Finset.mul_sum,hx,mul_zero]
      apply Fintype.linearIndependent_iff.mp h c
      funext i
      have hi : M.row i ∈ Submodule.span k (Set.range (M.row ∘ b)) := by
        rw [hsp]
        exact Submodule.subset_span (Set.mem_range_self _)
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        Matrix.row,Matrix.col,Matrix.transpose_apply] using hzero _ hi
    have he : Fintype.card D = Fintype.card E :=
      le_antisymm ((Pi.basisFun k E).card_le_card_of_linearIndependent hcol)
        ((Pi.basisFun k D).card_le_card_of_linearIndependent hli)
    let e := Fintype.equivOfCardEq he
    refine ⟨b ∘ e,?_⟩
    have hr : LinearIndependent k (M.submatrix (b ∘ e) id).row := hli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hr)).ne_zero
  · rintro ⟨a,ha⟩
    have hi := Matrix.linearIndependent_cols_of_det_ne_zero ha
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hi c
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,
      Matrix.submatrix_apply,Matrix.col,Matrix.transpose_apply,id_eq] using congrFun hc (a j)

end WScaling.Change

end

/-
An explicit polynomial map from raw coordinates and old displacement
coefficients to new displacement coefficients. Its coefficients belong
to any prescribed ring A containing q and r. The ring map to the chart
need not be injective.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {A R I J : Type*} [CommRing A] [CommRing R]

abbrev RawVars (B : Finset (I →₀ ℕ)) := I ⊕ ↥B

def raw (B : Finset (I →₀ ℕ)) (x : I → R) (H : MvPolynomial I R) : RawVars B → R :=
  Sum.elim x (fun a => coeff a.val H)

def rawX (B : Finset (I →₀ ℕ)) (i : I) : MvPolynomial (RawVars B) A :=
  X (Sum.inl i)

def rawH (B : Finset (I →₀ ℕ)) (a : B) : MvPolynomial (RawVars B) A :=
  X (Sum.inr a)

theorem eval_rawX (B : Finset (I →₀ ℕ)) (f : A →+* R) (x : I → R) (H : MvPolynomial I R) :
    eval₂Hom f (raw B x H) ∘ rawX B = x := by
  funext j
  rw [Function.comp_apply,rawX,eval₂Hom_X']
  rfl

theorem eval_rawH (B : Finset (I →₀ ℕ)) (f : A →+* R) (x : I → R) (H : MvPolynomial I R)
    (a : B) : eval₂Hom f (raw B x H) (rawH B a) = coeff a.val H := by
  rw [rawH,eval₂Hom_X']
  rfl

variable [DecidableEq I] [Fintype I]

def digitMap (B : Finset (I →₀ ℕ)) (d : ℕ) (i : I) (q r : A) (ρ : I → Option J) :
    MvPolynomial J (MvPolynomial (RawVars B) A) :=
  ∑ a : B, C (rawH B a) *
    (C (C (r ^ (d - a.val i))) *
      ∏ j, displacement i (C q) (C r) (rawX B) ρ j ^ a.val j)

def digitComponent (B : Finset (I →₀ ℕ)) (d : ℕ) (i : I) (q r : A) (ρ : I → Option J)
    (b : J →₀ ℕ) := coeff b (digitMap B d i q r ρ)

omit [Fintype I] in
def digitImage (d : ℕ) (i : I) (r s : R) (ρ : I → Option J)
    (x : I → R) (H : MvPolynomial I R) : MvPolynomial J R :=
  C (r ^ d) * eval₂Hom C (displacement i s 1 x ρ) H

theorem digitMap_eval (B : Finset (I →₀ ℕ)) (d : ℕ) (i : I) (q r : A) (ρ : I → Option J)
    (f : A →+* R) (s : R) (he : f q = f r * s)
    (x : I → R) (H : MvPolynomial I R) (hB : H.support ⊆ B) (hd : ∀ a ∈ B, a i ≤ d) :
    MvPolynomial.map (eval₂Hom f (raw B x H)) (digitMap B d i q r ρ) =
      digitImage d i (f r) s ρ x H := by
  rw [digitMap,map_sum,digitImage,eval_box B H hB,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul,map_C,eval₂Hom_C,eval_rawH,map_prod,map_pow,map_displacement,
    eval_rawX]
  have h := displacement_product i (f q) (f r) s x ρ he d a.val (hd a.val a.property)
  simp only [map_pow] at h
  rw [h,mul_left_comm]

theorem digitComponent_eval (B : Finset (I →₀ ℕ)) (d : ℕ) (i : I) (q r : A) (ρ : I → Option J)
    (f : A →+* R) (s : R) (he : f q = f r * s)
    (x : I → R) (H : MvPolynomial I R) (hB : H.support ⊆ B) (hd : ∀ a ∈ B, a i ≤ d)
    (b : J →₀ ℕ) :
    eval₂Hom f (raw B x H) (digitComponent B d i q r ρ b) =
      coeff b (digitImage d i (f r) s ρ x H) := by
  rw [digitComponent,← coeff_map,digitMap_eval B d i q r ρ f s he x H hB hd]

end WScaling.Change

end

/-
Reduction of the translated minor tests to scalar tests. For a table
of arbitrary polynomial entries we add one more copy of the same
independent noise. This is a triangular change of variables of the
first noise block. It preserves minor thresholds in both directions.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R S Γ I T D : Type*} [CommRing K] [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Gauge R Γ} {φ : K →+* R} {y : I → R} {t s δ : K}
    {w : Gauge S Γ} {ψ : K →+* S} {z : I → S}

def noisy (φ : K →+* R) (y : I → R) (t : K) (M : Table T D I K) : Table T D I R :=
  fun a j => noise φ y t (M a j)

theorem noise_twice (φ : K →+* R) (y : I → R) (t : K) (M : Table T D I K) :
    onCoeffs (noise φ y t) (noisy C X t M) =
    translate X (onCoeffs C (noisy φ y t M)) := by
  funext a j
  exact compose_shift φ y t t X y X (fun i => noise_X φ y t i) (M a j)

variable [Fintype D] [DecidableEq D]

theorem minor_noise (v : Gauge R Γ) (φ : K →+* R) (y : I → R) (t : K)
    (M : Table T D I K) (c : Γ) :
    MinorAt v (noisy φ y t M) c ↔
      ∃ a, c ≤ disc v φ y t (minor (noisy C X t M) a) := by
  have hm := minor_embedded v (noisy φ y t M) (v.poly I) C v.gauss_C c
  rw [← hm,← minor_shift _ _ c (fun i : I => v.gauss_X i),← noise_twice]
  simp only [MinorAt,minor_map,disc,Gauge.poly_apply]

theorem Matches.minors (h : Matches v φ y w ψ z t) (M : Table T D I K) (c : Γ) :
    MinorAt v (noisy φ y t M) c ↔ MinorAt w (noisy ψ z t M) c := by
  rw [minor_noise,minor_noise]
  exact exists_congr (fun a => by rw [h _])

end WScaling.Change

end

/-
Actual ambient charts. The old set A is described by an enumeration
e and a partial inverse σ, with the restriction to S described by ρ.
The latter may remove the changed label. Raw chart values are retained
because they are needed to return from displacement to absolute coordinates.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R M I J : Type*} [CommRing K] [CommRing R]

structure Labels (e : I → M) (σ : M → Option I) : Prop where
  left : ∀ j, σ (e j) = some j
  right : ∀ m j, σ m = some j → m = e j

def restrict (σ : M → Option I) (ρ : I → Option J) (m : M) : Option J :=
  (σ m).bind ρ

def chart (φ : K →+* R) (x : M → R) (σ : M → Option I) :
    MvPolynomial M K →+* MvPolynomial I R :=
  eval₂Hom (C.comp φ) (fun m => C (x m) + mask σ m)

def chartData (B : Finset (I →₀ ℕ)) (e : I → M) (σ : M → Option I)
    (φ : K →+* R) (x : M → R) (G : MvPolynomial M K) :=
  raw B (x ∘ e) (chart φ x σ G)

theorem chart_C (φ : K →+* R) (x : M → R) (σ : M → Option I) (c : K) :
    chart φ x σ (C c) = C (φ c) := eval₂Hom_C _ _ _

theorem chart_X (φ : K →+* R) (x : M → R) (σ : M → Option I) (m : M) :
    chart φ x σ (X m) = C (x m) + mask σ m := eval₂Hom_X' _ _ _

theorem chart_value (φ : K →+* R) (x : M → R) (σ : M → Option I) (G : MvPolynomial M K) :
    coeff 0 (chart φ x σ G) = eval₂Hom φ x G := by
  have he : constantCoeff.comp (chart φ x σ) = eval₂Hom φ x := by
    apply MvPolynomial.ringHom_ext <;> intro m
    · simp [chart_C]
    · simp only [RingHom.comp_apply,chart_X,map_add,mask,eval₂Hom_X']
      cases σ m <;> simp
  rw [← constantCoeff_eq]
  exact DFunLike.congr_fun he G

variable [DecidableEq M]

def scaleAxis (m : M) (s : K) : MvPolynomial M K →+* MvPolynomial M K :=
  eval₂Hom C (fun j => if j = m then C s * X m else X j)

def digit (d : ℕ) (m : M) (r s : K) (G : MvPolynomial M K) : MvPolynomial M K :=
  C (r ^ d) * scaleAxis m s G

variable [DecidableEq I] {e : I → M} {σ : M → Option I}

theorem chart_axis (h : Labels e σ) (φ : K →+* R) (x : M → R)
    (ρ : I → Option J) (i : I) (s : K) :
    (chart φ x (restrict σ ρ)).comp (scaleAxis (e i) s) =
    (eval₂Hom C (displacement i (φ s) 1 (x ∘ e) ρ)).comp (chart φ x σ) := by
  apply MvPolynomial.ringHom_ext <;> intro m
  · simp only [RingHom.comp_apply,scaleAxis,eval₂Hom_C,chart_C]
  · rw [RingHom.comp_apply,RingHom.comp_apply,scaleAxis,eval₂Hom_X',chart_X,map_add,eval₂Hom_C]
    by_cases hm : m = e i
    · subst m
      rw [if_pos rfl,map_mul,chart_C,chart_X]
      simp only [mask,restrict,h.left,Option.bind_some,eval₂Hom_X',displacement,
        if_true,Function.comp_apply,map_one]
      ring
    · rw [if_neg hm,chart_X]
      unfold mask restrict
      cases hs : σ m with
      | none => simp
      | some j =>
        have hj : j ≠ i := by
          rintro rfl
          exact hm (h.right _ _ hs)
        rw [eval₂Hom_X',displacement,if_neg hj]
        rfl

theorem chart_digit (h : Labels e σ) (φ : K →+* R) (x : M → R)
    (ρ : I → Option J) (d : ℕ) (i : I) (r s : K) (G : MvPolynomial M K) :
    chart φ x (restrict σ ρ) (digit d (e i) r s G) =
    digitImage d i (φ r) (φ s) ρ (x ∘ e) (chart φ x σ G) := by
  rw [digit,map_mul,chart_C,map_pow φ,← RingHom.comp_apply (chart _ _ _),
    chart_axis h,RingHom.comp_apply,digitImage]

variable [Fintype I]

theorem chart_digit_component {A : Type*} [CommRing A] (h : Labels e σ)
    (ι : A →+* K) (φ : K →+* R) (x : M → R)
    (ρ : I → Option J) (d : ℕ) (i : I) (q r : A) (s : K) (hs : ι q = ι r * s)
    (G : MvPolynomial M K) (B : Finset (I →₀ ℕ))
    (hB : (chart φ x σ G).support ⊆ B) (hd : ∀ a ∈ B, a i ≤ d) (b : J →₀ ℕ) :
    eval₂Hom (φ.comp ι) (chartData B e σ φ x G) (digitComponent B d i q r ρ b) =
      coeff b (chart φ x (restrict σ ρ) (digit d (e i) (ι r) s G)) := by
  rw [chart_digit h]
  apply digitComponent_eval _ _ _ _ _ _ _ _ _ _ _ hB hd
  rw [RingHom.comp_apply,RingHom.comp_apply,hs,map_mul]

end WScaling.Change

end

/-
Formal differentiation commutes with the noise map up to its common
scalar. The tests can already include arbitrary componentwise scalar
normalizations and all coefficients of any external shift variables.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R S Γ I T D : Type*} [CommRing K] [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Gauge R Γ} {φ : K →+* R} {y : I → R} {t s δ : K}
    {w : Gauge S Γ} {ψ : K →+* S} {z : I → S}

theorem derivative_noise (φ : K →+* R) (y : I → R) (t : K) (i : I)
    (p : MvPolynomial I K) :
    pderiv i (noise φ y t p) = C (φ t) * noise φ y t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [noise_C,pderiv_C,map_zero,mul_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,mul_add]
  | mul_X p j hp =>
    simp only [map_mul,pderiv_mul,map_add,noise_X,pderiv_C,zero_mul,zero_add,hp]
    by_cases h : j = i
    · subst j
      simp only [pderiv_X_self,map_one]
      ring
    · simp only [pderiv_X_of_ne h,map_zero]
      ring

theorem derivative_formula (p : MvPolynomial I R) (i : I) (m : I →₀ ℕ) :
    coeff m (pderiv i p) =
    ((Finsupp.single i 1 + m : I →₀ ℕ) i) • coeff (Finsupp.single i 1 + m) p := by
  classical
  rw [← coeff_X_mul m i]
  induction p using MvPolynomial.induction_on' with
  | monomial k a =>
    rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial]
    split
    · rename_i hk
      rw [hk]
    · simp
  | add p q hp hq =>
    rw [map_add,mul_add,coeff_add,coeff_add,hp,hq,smul_add]

theorem Gauge.nsmul_le (v : Gauge R Γ) (x : R) (n : ℕ) : v (n • x) ≤ v x := by
  induction n with
  | zero => rw [zero_smul,v.zero]; exact zero_le'
  | succ n h => rw [succ_nsmul]; exact (v.add _ _).trans (max_le h le_rfl)

theorem Gauge.derivative_le (v : Gauge R Γ) (p : MvPolynomial I R) (i : I) :
    v.gauss (pderiv i p) ≤ v.gauss p := by
  apply v.gauss_le.mpr
  intro m
  rw [derivative_formula]
  exact (v.nsmul_le _ _).trans (v.coeff_le _ _)

def gradient (φ : K →+* R) (y : I → R) (t : K)
    (f : T → MvPolynomial I K) (col : D → I) : Table T D I R :=
  fun a j => pderiv (col j) (noise φ y t (f a))

theorem gradient_noisy (φ : K →+* R) (y : I → R) (t : K)
    (f : T → MvPolynomial I K) (col : D → I) :
    gradient φ y t f col = noisy φ y t (fun a j => C t * pderiv (col j) (f a)) := by
  funext a j
  rw [gradient,noisy,derivative_noise,map_mul,noise_C]

theorem gradient_integral (f : T → MvPolynomial I K) (col : D → I)
    (h : ∀ a, disc v φ y t (f a) ≤ 1) :
    ∀ a j m, v (coeff m (gradient φ y t f col a j)) ≤ 1 := by
  intro a j m
  exact (v.coeff_le _ _).trans ((v.derivative_le _ _).trans (h a))

variable [Fintype D] [DecidableEq D]

theorem Matches.gradient_witness (h : Matches v φ y w ψ z t)
    (f : T → MvPolynomial I K) (col : D → I) (c : Γ) :
    MinorAt v (gradient φ y t f col) c ↔ MinorAt w (gradient ψ z t f col) c := by
  rw [gradient_noisy,gradient_noisy]
  exact h.minors _ _

end WScaling.Change

end

/-
The bounded box contains the entire old displacement table over every
chart. The degree proof uses only the degree of the corresponding
ambient variable, even when all other variables have arbitrary degrees.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R M I : Type*} [CommRing K] [CommRing R]

def box (I : Type*) [Fintype I] (d : ℕ) : Finset (I →₀ ℕ) := by
  classical
  exact Finset.univ.image (fun a : I → Fin (d+1) =>
    (Finsupp.equivFunOnFinite.symm (fun i => (a i).val)))

theorem mem_box [Fintype I] (d : ℕ) (a : I →₀ ℕ) :
    a ∈ box I d ↔ ∀ i, a i ≤ d := by
  classical
  rw [box,Finset.mem_image]
  constructor
  · rintro ⟨b,_,rfl⟩ i
    exact Nat.le_of_lt_succ (b i).isLt
  · intro ha
    refine ⟨fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩,Finset.mem_univ _,?_⟩
    ext i
    rfl

theorem degree_eval_axis (φ : K →+* R) (z : M → MvPolynomial I R)
    (m : M) (i : I) (h : degreeOf i (z m) ≤ 1) (h0 : ∀ j, j ≠ m → degreeOf i (z j) = 0)
    (G : MvPolynomial M K) :
    degreeOf i (eval₂Hom (C.comp φ) z G) ≤ degreeOf m G := by
  classical
  conv_lhs => rw [G.as_sum,map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro a ha
  rw [eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod]
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  apply le_trans (b := ∑ j ∈ a.support, a j * degreeOf i (z j))
  · exact Finset.sum_le_sum (fun j _ => degreeOf_pow_le _ _ _)
  rw [Finset.sum_eq_single m]
  · exact (Nat.mul_le_mul_left _ h).trans ((Nat.mul_one _).le.trans (monomial_le_degreeOf m ha))
  · intro j _ hj
    rw [h0 j hj,mul_zero]
  · intro hm
    rw [Finsupp.notMem_support_iff.mp hm,zero_mul]

variable [Nontrivial R] {e : I → M} {σ : M → Option I}

theorem chart_degree (h : Labels e σ) (φ : K →+* R) (x : M → R)
    (G : MvPolynomial M K) (i : I) :
    degreeOf i (chart φ x σ G) ≤ degreeOf (e i) G := by
  classical
  apply degree_eval_axis
  · apply (degreeOf_add_le _ _ _).trans
    simp [degreeOf_C,mask,h.left,degreeOf_X]
  · intro j hj
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_add_le _ _ _).trans
    unfold mask
    cases hs : σ j with
    | none => simp
    | some k =>
      have hn : i ≠ k := fun he => hj (he.symm ▸ h.right _ _ hs)
      simp [degreeOf_X,hn]

theorem chart_box [Fintype I] (h : Labels e σ) (φ : K →+* R) (x : M → R)
    (G : MvPolynomial M K) (d : ℕ) (hd : ∀ i, degreeOf (e i) G ≤ d) :
    (chart φ x σ G).support ⊆ box I d := by
  intro a ha
  apply (mem_box d a).mpr
  intro i
  exact (monomial_le_degreeOf i ha).trans ((chart_degree h _ _ _ _).trans (hd i))

end WScaling.Change

end

/-
Rank over residue fields. The observation rings and the two residue
fields may differ. We need only that π detects precisely the elements
of value 1 in the integral subring.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R S k l Γ I T D : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Field k] [Field l] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation R Γ} {φ : K →+* R} {y : I → R} {t s δ : K}
    {w : Valuation S Γ} {ψ : K →+* S} {z : I → S}

def IntegralTable (v : Valuation R Γ) (M : Table T D I R) : Prop :=
  ∀ i j m, v (coeff m (M i j)) ≤ 1

def integralMatrix (M : Table T D I R) (hM : IntegralTable v M) :
    Matrix (T × (I →₀ ℕ)) D v.integer :=
  Matrix.of fun i j => ⟨coeff i.2 (M i.1 j),hM i.1 j i.2⟩

def residueMatrix (π : v.integer →+* k) (M : Table T D I R) (hM : IntegralTable v M) :
    Matrix (T × (I →₀ ℕ)) D k :=
  (integralMatrix M hM).map π

variable [Fintype D] [DecidableEq D]

theorem lifted_det (M : Table T D I R) (hM : IntegralTable v M) (a : Choice T D I) :
    v.integer.subtype (((integralMatrix M hM).submatrix a id).det) = minor M a := by
  rw [RingHom.map_det]
  rfl

theorem residue_det (π : v.integer →+* k) (M : Table T D I R)
    (hM : IntegralTable v M) (a : Choice T D I) :
    π (((integralMatrix M hM).submatrix a id).det) =
      ((residueMatrix π M hM).submatrix a id).det := by
  rw [RingHom.map_det]
  rfl

theorem integral_minor (M : Table T D I R) (hM : IntegralTable v M) (a : Choice T D I) :
    v (minor M a) ≤ 1 := by
  rw [← lifted_det M hM a]
  exact ((integralMatrix M hM).submatrix a id).det.property

theorem residue_independent (π : v.integer →+* k) (hπ : ∀ x, π x ≠ 0 ↔ v x = 1)
    (M : Table T D I R) (hM : IntegralTable v M) :
    LinearIndependent k (residueMatrix π M hM).col ↔ MinorAt (Gauge.ofVal v) M 1 := by
  rw [independent_iff_picked,MinorAt]
  apply exists_congr
  intro a
  rw [← residue_det,hπ,Gauge.ofVal_apply]
  have he : v (((integralMatrix M hM).submatrix a id).det : R) = v (minor M a) :=
    congrArg v (lifted_det M hM a)
  rw [he]
  exact ⟨fun h => h.ge,fun h => le_antisymm (integral_minor M hM a) h⟩

end WScaling.Change

end

/-
Valuation control for actual ambient charts and their data. X denotes
the fully generic center. Specialization to integral polynomial tuples
can never increase a coefficient maximum.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R Γ M I : Type*} [CommRing K] [CommRing R] [LinearOrderedCommGroupWithZero Γ]

theorem mask_bound (v : Gauge R Γ) (σ : M → Option I) (m : M) : v.poly I (mask σ m) ≤ 1 := by
  unfold mask
  cases σ m with
  | none => rw [(v.poly I).zero]; exact zero_le'
  | some i => exact v.gauss_X i

theorem chart_bound (u : Gauge K Γ) (v : Gauge R Γ) (φ : K →+* R)
    (hφ : ∀ a, v (φ a) ≤ u a)
    (x : M → R) (hx : ∀ m, v (x m) ≤ 1) (σ : M → Option I)
    (G : MvPolynomial M K) : v.gauss (chart φ x σ G) ≤ u.gauss G := by
  apply u.eval_le (v.poly I) (C.comp φ) (fun a => (v.gauss_C _).le.trans (hφ a))
  intro m
  exact (v.poly I).iadd ((v.gauss_C _).le.trans (hx m)) (mask_bound v σ m)

theorem chartData_integral (u : Gauge K Γ) (v : Gauge R Γ) (φ : K →+* R)
    (hφ : ∀ a, v (φ a) ≤ u a)
    (x : M → R) (hx : ∀ m, v (x m) ≤ 1) (σ : M → Option I) (e : I → M)
    (G : MvPolynomial M K) (hG : u.gauss G ≤ 1) (B : Finset (I →₀ ℕ))
    (b : RawVars B) : v (chartData B e σ φ x G b) ≤ 1 := by
  cases b with
  | inl i => exact hx (e i)
  | inr a =>
    exact (v.coeff_le _ a.val).trans ((chart_bound u v φ hφ x hx σ G).trans hG)

theorem generic_value (G : MvPolynomial M K) : eval₂Hom C X G = G := by
  have he : (eval₂Hom C X : MvPolynomial M K →+* MvPolynomial M K) = RingHom.id _ := by
    ext <;> simp
  exact DFunLike.congr_fun he G

end WScaling.Change

end

/-
The bridge for one bounded observation. Pair records the old equality
of all noisy polynomial tests. The labels I describe A and ρ restricts
the displacement to S. Any desired list of output exponents is allowed.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {A K R S Γ M I J L : Type*} [CommRing A] [CommRing K] [CommRing R] [CommRing S]
    [LinearOrderedCommGroupWithZero Γ] [Fintype I]

structure Pair (u : Gauge K Γ) (G : MvPolynomial M K) (d : ℕ)
    (e : I → M) (σ : M → Option I)
    (v : Gauge R Γ) (φ : K →+* R) (x : M → R)
    (w : Gauge S Γ) (ψ : K →+* S) (z : M → S) (t : K) : Prop where
  labels : Labels e σ
  degree : ∀ i, degreeOf (e i) G ≤ d
  integral : u.gauss G ≤ 1
  iso : ∀ a, v (φ a) = u a
  iso' : ∀ a, w (ψ a) = u a
  left : ∀ m, v (x m) ≤ 1
  right : ∀ m, w (z m) ≤ 1
  radius : u t ≤ 1
  tests : Matches v φ (chartData (box I d) e σ φ x G)
    w ψ (chartData (box I d) e σ ψ z G) t

def observe (φ : K →+* R) (x : M → R) (σ : M → Option J)
    (G : MvPolynomial M K) (b : L → J →₀ ℕ) (l : L) : R :=
  coeff (b l) (chart φ x σ G)

variable {u : Gauge K Γ} {G : MvPolynomial M K} {d : ℕ} {e : I → M} {σ : M → Option I}
    {v : Gauge R Γ} {φ : K →+* R} {x : M → R} {w : Gauge S Γ} {ψ : K →+* S}
    {z : M → S} {t : K}

theorem Pair.left_data (h : Pair u G d e σ v φ x w ψ z t) :
    ∀ a, v (chartData (box I d) e σ φ x G a) ≤ 1 :=
  chartData_integral u v φ (fun a => (h.iso a).le) x h.left σ e G h.integral _

theorem Pair.right_data (h : Pair u G d e σ v φ x w ψ z t) :
    ∀ a, w (chartData (box I d) e σ ψ z G a) ≤ 1 :=
  chartData_integral u w ψ (fun a => (h.iso' a).le) z h.right σ e G h.integral _

variable [Nontrivial R] [Nontrivial S] [DecidableEq I] [DecidableEq M]

theorem component_box (he : Labels e σ) (hd : ∀ i, degreeOf (e i) G ≤ d)
    (ι : A →+* K) (φ : K →+* R) (x : M → R)
    (ρ : I → Option J) (i : I) (q r : A) (s : K) (hs : ι q = ι r * s) (b : J →₀ ℕ) :
    eval₂Hom (φ.comp ι) (chartData (box I d) e σ φ x G)
      (digitComponent (box I d) d i q r ρ b) =
      coeff b (chart φ x (restrict σ ρ) (digit d (e i) (ι r) s G)) :=
  chart_digit_component he ι φ x ρ d i q r s hs G _ (chart_box he φ x G d hd)
    (fun a ha => (mem_box _ a).mp ha i) b

theorem normalized_box (he : Labels e σ) (hd : ∀ i, degreeOf (e i) G ≤ d)
    (ι : A →+* K) (φ : K →+* R) (x : M → R)
    (ρ : I → Option J) (i : I) (q r : A) (s : K) (hs : ι q = ι r * s)
    (c : K) (b : L → J →₀ ℕ) :
    normalized ι (digitComponent (box I d) d i q r ρ ∘ b)
        φ (chartData (box I d) e σ φ x G) c =
      observe φ x (restrict σ ρ) (C c * digit d (e i) (ι r) s G) b := by
  funext l
  rw [normalized,Function.comp_apply,component_box he hd ι φ x ρ i q r s hs,
    observe,map_mul,chart_C,coeff_C_mul]

/-- The new normalized table has identical value functions on both
charts, first at the full remaining precision. -/
theorem Pair.move (h : Pair u G d e σ v φ x w ψ z t)
    (ι : A →+* K) (hι : ∀ a, u (ι a) ≤ 1)
    (ρ : I → Option J) (i : I) (q r : A) (s : K) (hs : ι q = ι r * s)
    (c : K) (b : L → J →₀ ℕ) :
    Matches v φ (observe φ x (restrict σ ρ) (C c * digit d (e i) (ι r) s G) b)
      w ψ (observe ψ z (restrict σ ρ) (C c * digit d (e i) (ι r) s G) b) (c*t) := by
  rw [← normalized_box h.labels h.degree ι φ x ρ i q r s hs,
    ← normalized_box h.labels h.degree ι ψ z ρ i q r s hs]
  exact h.tests.exact ι _ c (fun a => (h.iso _).le.trans (hι a))
    (fun a => (h.iso' _).le.trans (hι a)) h.left_data h.right_data
    ((h.iso t).le.trans h.radius) ((h.iso' t).le.trans h.radius)

end WScaling.Change

end

/-
Chart substitution commutes with extracting displacement coefficients.
Consequently both the raw tuple and the observed table specialize by
applying a scalar homomorphism to each component.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R S M I L : Type*} [CommRing K] [CommRing R] [CommRing S]
    {φ : K →+* R} {ψ : K →+* S}

theorem chart_natural (f : R →+* S) (hf : f.comp φ = ψ)
    (x : M → R) (σ : M → Option I) (G : MvPolynomial M K) :
    MvPolynomial.map f (chart φ x σ G) = chart ψ (f ∘ x) σ G := by
  have he : (MvPolynomial.map f).comp (chart φ x σ) = chart ψ (f ∘ x) σ := by
    apply MvPolynomial.ringHom_ext <;> intro m
    · rw [RingHom.comp_apply,chart_C,map_C,chart_C,← RingHom.comp_apply f φ,hf]
    · rw [RingHom.comp_apply,chart_X,map_add,map_C,map_mask,chart_X,Function.comp_apply]
  exact DFunLike.congr_fun he G

theorem data_natural (f : R →+* S) (hf : f.comp φ = ψ)
    (x : M → R) (σ : M → Option I) (e : I → M) (G : MvPolynomial M K)
    (B : Finset (I →₀ ℕ)) :
    f ∘ chartData B e σ φ x G = chartData B e σ ψ (f ∘ x) G := by
  funext a
  cases a with
  | inl i => rfl
  | inr a =>
    change f (coeff a.val (chart φ x σ G)) = coeff a.val (chart ψ (f ∘ x) σ G)
    rw [← coeff_map,chart_natural f hf]

theorem observe_natural (f : R →+* S) (hf : f.comp φ = ψ)
    (x : M → R) (σ : M → Option I) (G : MvPolynomial M K) (b : L → I →₀ ℕ) :
    f ∘ observe φ x σ G b = observe ψ (f ∘ x) σ G b := by
  funext a
  rw [Function.comp_apply,observe,← coeff_map,chart_natural f hf,observe]

theorem noise_natural (f : R →+* S) (hf : f.comp φ = ψ)
    (y : I → R) (t : K) (p : MvPolynomial I K) :
    MvPolynomial.map f (noise φ y t p) = noise ψ (f ∘ y) t p := by
  have he : (MvPolynomial.map f).comp (noise φ y t) = noise ψ (f ∘ y) t := by
    apply MvPolynomial.ringHom_ext <;> intro a
    · rw [RingHom.comp_apply,noise_C,map_C,noise_C,← RingHom.comp_apply f φ,hf]
    · rw [RingHom.comp_apply,noise_X,map_add,map_C,map_mul,map_C,map_X,
        ← RingHom.comp_apply f φ,hf,noise_X,Function.comp_apply]
  exact DFunLike.congr_fun he p

end WScaling.Change

end

/-
Degree bound for the polynomial tuples to be tested on a coordinate
chart. Constants and independent affine displacements are allowed. We
transpose the two coefficient blocks.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial

variable {K R M I : Type*} [CommRing K] [CommRing R]

def transpose (K M I : Type*) [CommRing K] :
    MvPolynomial I (MvPolynomial M K) →+* MvPolynomial M (MvPolynomial I K) :=
  eval₂Hom (MvPolynomial.map C) (C ∘ X)

theorem transpose_C (p : MvPolynomial M K) :
    transpose K M I (C p) = MvPolynomial.map C p := eval₂Hom_C _ _ _

theorem transpose_X (i : I) : transpose K M I (X i) = C (X i) := eval₂Hom_X' _ _ _

theorem transpose_coeff (p : MvPolynomial I (MvPolynomial M K)) (a : I →₀ ℕ) (b : M →₀ ℕ) :
    coeff a (coeff b (transpose K M I p)) = coeff b (coeff a p) := by
  classical
  induction p using MvPolynomial.induction_on generalizing a with
  | C x =>
    rw [transpose_C,coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,transpose_X,mul_comm _ (C _),coeff_C_mul,mul_comm,coeff_mul_X',coeff_mul_X']
    split
    · exact hp _
    · rw [coeff_zero]

theorem transpose_bound (p : MvPolynomial I (MvPolynomial M K)) (a : I →₀ ℕ) (m : M) :
    degreeOf m (coeff a p) ≤ degreeOf m (transpose K M I p) := by
  apply degreeOf_le_iff.mpr
  intro b hb
  apply monomial_le_degreeOf m
  rw [mem_support_iff] at hb ⊢
  intro h0
  rw [← transpose_coeff,h0,coeff_zero] at hb
  exact hb rfl

theorem transpose_mask (σ : M → Option I) (m : M) :
    transpose K M I (mask σ m) = C (mask σ m) := by
  unfold mask
  cases σ m <;> simp [transpose_X]

theorem transpose_chart (x : M → MvPolynomial M K) (σ : M → Option I) (G : MvPolynomial M K) :
    transpose K M I (chart C x σ G) =
    eval₂Hom (C.comp C) (fun j => MvPolynomial.map C (x j) + C (mask σ j)) G := by
  have he : (transpose K M I).comp (chart C x σ) =
      eval₂Hom (C.comp C) (fun j => MvPolynomial.map C (x j) + C (mask σ j)) := by
    apply MvPolynomial.ringHom_ext <;> intro m
    · rw [RingHom.comp_apply,chart_C,transpose_C,map_C,eval₂Hom_C,RingHom.comp_apply]
    · rw [RingHom.comp_apply,chart_X,map_add,transpose_C,transpose_mask,eval₂Hom_X']
  exact DFunLike.congr_fun he G

theorem degree_map_le (f : K →+* R) (p : MvPolynomial M K) (m : M) :
    degreeOf m (MvPolynomial.map f p) ≤ degreeOf m p := by
  apply degreeOf_le_iff.mpr
  intro a ha
  apply monomial_le_degreeOf m
  rw [mem_support_iff] at ha ⊢
  rw [coeff_map] at ha
  exact fun he => ha (by rw [he,map_zero])

/-- An integral or nonintegral affine coordinate chart with no mixing
between the ambient variables. -/
def Axes (x : M → MvPolynomial M K) : Prop :=
  ∀ m, degreeOf m (x m) ≤ 1 ∧ ∀ j, j ≠ m → degreeOf m (x j) = 0

theorem Axes.all {x : M → MvPolynomial M K} (h : Axes x) (m j : M) :
    degreeOf m (x j) ≤ 1 := by
  by_cases he : j = m
  · subst j
    exact (h m).1
  · rw [(h m).2 _ he]; exact Nat.zero_le _

theorem Axes.chart_bound {x : M → MvPolynomial M K} (h : Axes x) (m : M)
    (σ : M → Option I) (G : MvPolynomial M K) (a : I →₀ ℕ) :
    degreeOf m (coeff a (chart C x σ G)) ≤ degreeOf m G := by
  apply (transpose_bound _ _ _).trans
  rw [transpose_chart]
  apply degree_eval_axis
  · apply (degreeOf_add_le _ _ _).trans
    rw [degreeOf_C]
    exact max_le ((degree_map_le _ _ _).trans (h m).1) (Nat.zero_le _)
  · intro j hj
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_add_le _ _ _).trans
    rw [degreeOf_C]
    exact max_le ((degree_map_le _ _ _).trans ((h m).2 j hj).le) le_rfl

theorem Axes.data_bound {x : M → MvPolynomial M K} (h : Axes x)
    (σ : M → Option I) (e : I → M) (G : MvPolynomial M K)
    (B : Finset (I →₀ ℕ)) {d : ℕ} (h1 : 1 ≤ d) (hd : ∀ m, degreeOf m G ≤ d) :
    ∀ m a, degreeOf m (chartData B e σ C x G a) ≤ d := by
  intro m a
  cases a with
  | inl j => exact (h.all m (e j)).trans h1
  | inr a => exact (h.chart_bound m σ G a.val).trans (hd m)

end WScaling.Change

end
