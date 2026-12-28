import WeightedEdmonds.Cube.Taylor
import WeightedEdmonds.Valuation.Scales

/-!
# Splitting a Gauss valuation into two blocks of variables

A coefficientwise valuation can be read either on the joint polynomial
or successively on the two variable blocks. The bound is expressed at
arbitrary thresholds coming from scalar elements, including zero.
-/

noncomputable section
namespace Weighted.Gauss
open MvPolynomial

variable {K Γ V U : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ)

theorem split_map (p : MvPolynomial (V ⊕ U) u.integer) :
    sumAlgEquiv K V U (inc u (V ⊕ U) p) =
      map (inc u U) (sumAlgEquiv u.integer V U p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [inc]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    cases i <;> simp [inc]

theorem split_integral (p : MvPolynomial (V ⊕ U) K) :
    norm u p ≤ 1 ↔ ∀ a, norm u (coeff a (sumAlgEquiv K V U p)) ≤ 1 := by
  constructor
  · intro h a
    obtain ⟨P,hP⟩ := lift h
    change inc u _ P = _ at hP
    rw [← hP,split_map,coeff_map]
    exact integral _
  · intro h
    have he : sumAlgEquiv K V U p ∈ Set.range (MvPolynomial.map (σ := V) (inc u U)) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro v hv
      obtain ⟨a,_,rfl⟩ := mem_coeffs_iff.mp hv
      exact lift (h a)
    obtain ⟨P,hP⟩ := he
    obtain ⟨Q,rfl⟩ := (sumAlgEquiv u.integer V U).surjective P
    rw [← split_map] at hP
    rw [← (sumAlgEquiv K V U).injective hP]
    exact integral _

theorem norm_le_zero_iff (p : MvPolynomial U K) : norm u p ≤ 0 ↔ p = 0 :=
  ⟨fun h ↦ by_contra fun hp ↦ (positive u hp).not_ge h, fun h ↦ by rw [h,norm_zero]⟩

theorem norm_scale_iff {c : K} (hc : c ≠ 0) (p : MvPolynomial U K) :
    norm u p ≤ u c ↔ norm u (C c⁻¹ * p) ≤ 1 := by
  rw [norm_C_mul,u.map_inv,inv_mul_le_iff₀ (u.pos_iff.mpr hc),mul_one]

theorem split_le (p : MvPolynomial (V ⊕ U) K) (c : K) :
    norm u p ≤ u c ↔ ∀ a, norm u (coeff a (sumAlgEquiv K V U p)) ≤ u c := by
  by_cases hc : c = 0
  · simp only [hc,u.map_zero,norm_le_zero_iff]
    constructor
    · intro h a
      rw [h,map_zero,coeff_zero]
    · intro h
      apply (sumAlgEquiv K V U).injective
      ext a
      rw [map_zero,coeff_zero,h]
  rw [norm_scale_iff u hc,split_integral,map_mul]
  have hh : sumAlgEquiv K V U (C c⁻¹) = C (C c⁻¹) := by simp
  rw [hh]
  apply forall_congr'
  intro a
  rw [coeff_C_mul,← norm_scale_iff u hc]

theorem norm_ext (p : MvPolynomial U K) (q : MvPolynomial V K)
    (h : ∀ c : K, norm u p ≤ u c ↔ norm u q ≤ u c) : norm u p = norm u q := by
  obtain ⟨a,ha⟩ := attains u p
  obtain ⟨b,hb⟩ := attains u q
  exact ((h _).mpr hb.le |>.trans_eq hb.symm).antisymm ((h _).mp ha.le |>.trans_eq ha.symm)

end Weighted.Gauss

end

/-!
# A single minor score detects all changes on nested noisy charts

The basis is arbitrary but fixed across the comparison.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module

variable {K Γ k U V I J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (Y : I → MvPolynomial U K)
    (δ : U → MvPolynomial V u.integer) {s : K} {d B : ℕ}
    [Fintype J] [DecidableEq J] (b : Basis J K (restrictTotalDegree I K B))

theorem noisy_le (s : K) (f : MvPolynomial I K) :
    norm u (aeval (noisy (sub δ ∘ Y) s) f) ≤ norm u (aeval (noisy Y s) f) := by
  rw [← noisy_sub Y δ,← sub_aeval,AlgHom.comp_apply]
  exact sub_le _ _

theorem noisy_measure_le (hs : s ≠ 0) :
    measure u b (noisy (sub δ ∘ Y) s) ≤ measure u b (noisy Y s) :=
  measure_le u _ _ _ (independent_noise _ hs) (fun f _ ↦ noisy_le _ _ _ f)

include r in
theorem Data.score_noisy [Fintype I] [Finite V] (hs : s ≠ 0)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d) (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (h : ∀ j i, degreeOf j (sub δ (Y i)) ≤ d) :
    measure u b (noisy Y s) = measure u b (noisy (sub δ ∘ Y) s) ↔
      ∀ f : MvPolynomial I K,
      norm u (aeval (noisy (sub δ ∘ Y) s) f) = norm u (aeval (noisy Y s) f) := by
  rw [measure_eq_iff _ _ _ _ (independent_noise _ hs) (independent_noise _ hs)
    (fun f _ ↦ noisy_le _ _ _ f)]
  exact ⟨fun he ↦ r.nested_noisy Y δ hs hr hd hb h
    (fun f hf ↦ he f ((mem_restrictTotalDegree _ _ _).mpr hf)),fun he f _ ↦ he f⟩

end Weighted.Gauss

end

/-!
# Passing from one scale to a coarser scale

The fresh noise has magnitude at least that of the old noise. An
integral substitution realizes the sum of the two noises from the fresh
one. The converse specialization just sets the old noise to zero.
This gives the change-of-precision formula with true Taylor coefficients.
-/

noncomputable section

namespace Weighted.Gauss

open MvPolynomial WeightedCube.Jet

variable {K Γ U V I : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (Y : I → MvPolynomial U K) (Z : I → MvPolynomial V K)

theorem sub_X (δ : U → MvPolynomial V u.integer) (i : U) :
    sub δ (X i) = inc u V (δ i) := aeval_X _ _

theorem sub_rename {W : Type} (δ : U → MvPolynomial V u.integer)
    (e : W → U) (f : W → V) (h : ∀ i, δ (e i) = X (f i)) (p : MvPolynomial W K) :
    sub δ (rename e p) = rename f p := by
  have hh : (sub δ).comp (rename e) = rename f := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,rename_X,sub_X,h,inc,map_X,rename_X]
  exact DFunLike.congr_fun hh p

def extra (Y : I → MvPolynomial U K) (t : K) (i : I) : MvPolynomial (I ⊕ U) K :=
  rename Sum.inr (Y i) + C t * X (.inl i)

theorem extra_eq {s t : K} (hs : u s ≤ u t) (p : MvPolynomial I K) :
    norm u (aeval (extra (noisy Y s) t) p) = norm u (aeval (noisy Y t) p) := by
  apply le_antisymm
  · obtain ⟨a,ha⟩ := (order_compares u t s).mp hs
    let δ : U ⊕ I → MvPolynomial (I ⊕ (U ⊕ I)) u.integer :=
      Sum.elim (fun j ↦ X (.inr (.inl j))) (fun i ↦ X (.inl i) + C a * X (.inr (.inr i)))
    have he : sub δ ∘ noisy Y t = extra (noisy Y s) t := by
      funext i
      rw [Function.comp_apply,noisy,map_add,map_mul,sub_C,sub_X,
        sub_rename δ Sum.inl (Sum.inr ∘ Sum.inl) (fun _ ↦ rfl),
        extra,noisy,map_add,map_mul,rename_C,rename_X,rename_rename]
      rw [ha,map_mul]
      simp only [δ,Sum.elim_inr,inc,map_add,map_mul,map_X,map_C,mul_add,mul_assoc]
      rw [add_comm (C t * X _),← add_assoc]
    rw [← he,← sub_aeval,AlgHom.comp_apply]
    exact sub_le _ _
  · let δ : I ⊕ (U ⊕ I) → MvPolynomial (U ⊕ I) u.integer :=
      Sum.elim (fun i ↦ X (.inr i)) (Sum.elim (fun i ↦ X (.inl i)) (fun _ ↦ 0))
    have he : sub δ ∘ extra (noisy Y s) t = noisy Y t := by
      funext i
      rw [Function.comp_apply,extra,noisy,map_add,map_add,map_mul (rename _),rename_C,rename_X,rename_rename,
        map_add,sub_rename δ (Sum.inr ∘ Sum.inl) Sum.inl (fun _ ↦ rfl),map_mul,
        map_mul,sub_C,sub_C,sub_X,sub_X]
      simp [δ,inc,noisy]
    rw [← he,← sub_aeval,AlgHom.comp_apply]
    exact sub_le _ _

theorem extra_split (t : K) (p : MvPolynomial I K) :
    sumAlgEquiv K I U (aeval (extra Y t) p) = map (aeval Y).toRingHom (taylor t p) := by
  have he (r : MvPolynomial U K) : sumAlgEquiv K I U (rename Sum.inr r) = C r :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr K I U) r
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,MvPolynomial.algebraMap_eq,taylor,eval₂Hom_C,RingHom.comp_apply,
      map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,MvPolynomial.algebraMap_eq]
    simp
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X x i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul,aeval_X,extra,map_add,he,map_mul]
    congr 1
    simp [taylor]

theorem levels {s t : K} (hs : u s ≤ u t) (p : MvPolynomial I K) (c : K) :
    norm u (aeval (noisy Y t) p) ≤ u c ↔
      ∀ a, norm u (aeval (noisy Y s) (coeff a (taylor t p))) ≤ u c := by
  rw [← extra_eq Y hs, split_le,extra_split]
  simp only [coeff_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]

theorem coarsen {s t : K} (hs : u s ≤ u t)
    (h : ∀ f : MvPolynomial I K, norm u (aeval (noisy Y s) f) = norm u (aeval (noisy Z s) f))
    (p : MvPolynomial I K) :
    norm u (aeval (noisy Y t) p) = norm u (aeval (noisy Z t) p) := by
  apply norm_ext
  intro c
  rw [levels Y hs,levels Z hs]
  exact forall_congr' fun a ↦ by rw [h]

end Weighted.Gauss

end

/-!
# Exact finite precision and the chart criterion

A point known coefficientwise modulo the noise scale determines the
valuation of every polynomial test. The one-score test implies agreement
with any coarser scale, and with arbitrary lifts at the input precision.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module

variable {K Γ k U V I J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (Y Z : I → MvPolynomial U K)
    {s t : K}

theorem within {p : MvPolynomial U K} (hs : s ≠ 0) (h : norm u p ≤ u s) :
    ∃ P : MvPolynomial U u.integer, p = C s * inc u U P := by
  obtain ⟨P,hP⟩ := lift ((norm_scale_iff u hs p).mp h)
  refine ⟨P,?_⟩
  rw [inc,hP,← mul_assoc,← map_mul,mul_inv_cancel₀ hs,map_one,one_mul]

theorem shift_le (hs : s ≠ 0) (h : ∀ i, norm u (Z i - Y i) ≤ u s)
    (p : MvPolynomial I K) :
    norm u (aeval (noisy Z s) p) ≤ norm u (aeval (noisy Y s) p) := by
  choose d hd using fun i ↦ within hs (h i)
  let δ : U ⊕ I → MvPolynomial (U ⊕ I) u.integer :=
    Sum.elim (fun i ↦ X (.inl i)) (fun i ↦ rename Sum.inl (d i) + X (.inr i))
  have he : sub δ ∘ noisy Y s = noisy Z s := by
    funext i
    rw [Function.comp_apply,noisy,map_add,map_mul,sub_C,sub_X,
      sub_rename δ Sum.inl Sum.inl (fun _ ↦ rfl),noisy]
    have heq : Z i = Y i + C s * inc u U (d i) := by rw [← hd]; exact (add_sub_cancel _ _).symm
    rw [heq,map_add,map_mul,rename_C]
    simp only [δ,Sum.elim_inr,inc,map_add,map_rename,map_X,mul_add,add_assoc]
  rw [← he,← sub_aeval,AlgHom.comp_apply]
  exact sub_le _ _

theorem same_precision (hs : s ≠ 0) (h : ∀ i, norm u (Z i - Y i) ≤ u s)
    (p : MvPolynomial I K) :
    norm u (aeval (noisy Z s) p) = norm u (aeval (noisy Y s) p) := by
  apply (shift_le Y Z hs h p).antisymm
  apply shift_le Z Y hs _ p
  intro i
  rw [← neg_sub (Z i) (Y i)]
  apply (norm_le_iff u).mpr
  intro a
  rw [coeff_neg,u.map_neg]
  exact (norm_le_iff u).mp (h i) a

theorem coarse_eq (hs : s ≠ 0) (h : ∀ i, norm u (Z i - Y i) ≤ u s) (ht : u s ≤ u t)
    (p : MvPolynomial I K) :
    norm u (aeval (noisy Z t) p) = norm u (aeval (noisy Y t) p) :=
  coarsen Z Y ht (same_precision Y Z hs h) p

variable [Fintype J] [DecidableEq J] {d B : ℕ}
    (b : Basis J K (restrictTotalDegree I K B))

theorem measure_lift (hs : s ≠ 0) (h : ∀ i, norm u (Z i - Y i) ≤ u s) :
    measure u b (noisy Y s) = measure u b (noisy Z s) := by
  apply (measure_eq_iff u b _ _ (independent_noise _ hs) (independent_noise _ hs)
    (fun f _ ↦ (same_precision Y Z hs h f).le)).mpr
  exact fun f _ ↦ same_precision Y Z hs h f

include r in
theorem Data.precision_criterion [Fintype I] [Finite V]
    (δ : U → MvPolynomial V u.integer) (hs : s ≠ 0)
    (hr : 1 ≤ Fintype.card I) (hd : 1 ≤ d) (hb : Weighted.Chart.testDegree (Fintype.card I) d ≤ B)
    (h : ∀ j i, degreeOf j (sub δ (Y i)) ≤ d) :
    measure u b (noisy Y s) = measure u b (noisy (sub δ ∘ Y) s) ↔
      ∀ t : K, u s ≤ u t → ∀ f : MvPolynomial I K,
      norm u (aeval (noisy (sub δ ∘ Y) t) f) = norm u (aeval (noisy Y t) f) := by
  rw [r.score_noisy Y δ b hs hr hd hb h]
  exact ⟨fun he _ ht ↦ coarsen _ _ ht he, fun he ↦ he s le_rfl⟩

end Weighted.Gauss

end

/-!
# Scaling designated variables

Every coefficient acquires the noise scale raised to its noise degree.
Every maximal minor therefore has a single slope. This step is valid in
arbitrary characteristic.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Matrix WeightedCube.Minor

variable {K U I J : Type} [Field K]

def amount (w : U → ℕ) (a : U →₀ ℕ) : ℕ := ∑ i ∈ a.support, w i * a i

def scale (w : U → ℕ) (s : K) : MvPolynomial U K →+* MvPolynomial U K :=
  eval₂Hom C (fun i ↦ C (s^(w i)) * X i)

theorem scale_monomial (w : U → ℕ) (s x : K) (a : U →₀ ℕ) :
    scale w s (monomial a x) = monomial a (x * s^(amount w a)) := by
  rw [scale,eval₂Hom_monomial]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,← map_pow,← pow_mul,← map_prod,
    Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc,← map_mul]
  exact monomial_eq.symm

theorem scale_coeff (w : U → ℕ) (s : K) (p : MvPolynomial U K) (a : U →₀ ℕ) :
    coeff a (scale w s p) = coeff a p * s^amount w a := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e x =>
    rw [scale_monomial,coeff_monomial,coeff_monomial]
    split
    · next he => rw [he]
    · rw [zero_mul]
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,add_mul]

def flag : U ⊕ I → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

theorem scale_left (s : K) (p : MvPolynomial U K) :
    scale (flag (I := I)) s (rename Sum.inl p) = rename Sum.inl p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,scale,eval₂Hom_C]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,rename_X]
    simp [scale,flag]

theorem scale_noisy (Y : I → MvPolynomial U K) (s : K) (p : MvPolynomial I K) :
    aeval (noisy Y s) p = scale flag s (aeval (noisy Y 1) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C,MvPolynomial.algebraMap_eq,scale,eval₂Hom_C]
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | mul_X _ i h =>
    rw [map_mul,map_mul,map_mul,h,aeval_X,aeval_X,noisy,noisy,map_add,scale_left]
    simp [scale,flag]

theorem noisy_coeff (Y : I → MvPolynomial U K) (s : K) (p : MvPolynomial I K)
    (a : U ⊕ I →₀ ℕ) :
    coeff a (aeval (noisy Y s) p) = coeff a (aeval (noisy Y 1) p) * s^amount flag a := by
  rw [scale_noisy Y s p,scale_coeff]

variable [Fintype J] [DecidableEq J]

def minor (Y : I → MvPolynomial U K) (s : K) (f : J → MvPolynomial I K)
    (e : J → U ⊕ I →₀ ℕ) : Matrix J J K :=
  Matrix.of fun i j ↦ coeff (e j) (aeval (noisy Y s) (f i))

def slope (e : J → U ⊕ I →₀ ℕ) := ∑ j, amount flag (e j)

theorem minor_scale (Y : I → MvPolynomial U K) (s : K) (f : J → MvPolynomial I K)
    (e : J → U ⊕ I →₀ ℕ) :
    (minor Y s f e).det = (minor Y 1 f e).det * s^slope e := by
  have h : minor Y s f e = minor Y 1 f e * Matrix.diagonal (fun j ↦ s^amount flag (e j)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact noisy_coeff _ _ _ _
  rw [h,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum,slope]

end Weighted.Gauss

end

/-!
# Every nonzero minor has bounded slope

The upper bound is a sum of row degrees. This gives the slope
bound and the degree-sensitive score bound in one argument.
-/

noncomputable section
namespace Weighted.Gauss
open MvPolynomial Matrix

variable {K U I J : Type} [Field K]

def Limited (w : U → ℕ) (n : ℕ) (p : MvPolynomial U K) : Prop :=
  ∀ a, coeff a p ≠ 0 → amount w a ≤ n

namespace Limited

variable {w : U → ℕ} {n m : ℕ} {p q : MvPolynomial U K}

theorem constant (n : ℕ) (c : K) : Limited w n (C c) := by
  classical
  intro a h
  by_cases ha : a = 0
  · simp [ha,amount]
  · exact (h (by simp [coeff_C,Ne.symm ha])).elim

theorem var (i : U) : Limited w (w i) (X i : MvPolynomial U K) := by
  classical
  intro a h
  rw [coeff_X'] at h
  split at h
  · next e => subst a; simp [amount,Finsupp.support_single_ne_zero _ one_ne_zero]
  · exact (h rfl).elim

theorem add (hp : Limited w n p) (hq : Limited w n q) : Limited w n (p+q) := by
  intro a h
  rw [coeff_add] at h
  by_cases e : coeff a p = 0
  · exact hq _ (by simpa [e] using h)
  · exact hp _ e

theorem mono (hp : Limited w n p) (h : n ≤ m) : Limited w m p :=
  fun a ha ↦ (hp a ha).trans h

theorem amount_add (w : U → ℕ) (a b : U →₀ ℕ) :
    amount w (a+b) = amount w a + amount w b :=
  Finsupp.sum_add_index' (h := fun i d ↦ w i * d) (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)

theorem mul (hp : Limited w n p) (hq : Limited w m q) : Limited w (n+m) (p*q) := by
  classical
  intro a ha
  rw [coeff_mul] at ha
  obtain ⟨b,hb,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [← Finset.mem_antidiagonal.mp hb,amount_add]
  exact Nat.add_le_add (hp _ (left_ne_zero_of_mul hne)) (hq _ (right_ne_zero_of_mul hne))

theorem pow (hp : Limited w n p) (l : ℕ) : Limited w (l*n) (p^l) := by
  induction l with
  | zero => rw [pow_zero,← map_one C]; exact constant _ _
  | succ l ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hp

theorem prod (S : Finset I) (e : I → ℕ) (f : I → MvPolynomial U K)
    (h : ∀ i, Limited w (e i) (f i)) : Limited w (∑ i ∈ S, e i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,← map_one C]; exact constant _ _
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi]; exact (h i).mul ih

theorem left (p : MvPolynomial U K) :
    Limited (flag (I := I)) 0 (rename Sum.inl p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [rename_C]; exact constant _ _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ i hp => rw [map_mul,rename_X]; exact hp.mul (var _)

theorem noisy (Y : I → MvPolynomial U K) (s : K) (f : MvPolynomial I K) :
    Limited flag f.totalDegree (aeval (Gauss.noisy Y s) f) := by
  have h (i) : Limited flag 1 (Gauss.noisy Y s i) :=
    ((left _).mono (Nat.zero_le _)).add ((constant 0 s).mul (var (Sum.inr i)))
  have he (a) (ha : a ∈ f.support) :
      Limited flag f.totalDegree (aeval (Gauss.noisy Y s) (monomial a (coeff a f))) := by
    rw [aeval_monomial,MvPolynomial.algebraMap_eq]
    unfold Finsupp.prod
    have hh := prod a.support (fun i ↦ a i) (fun i ↦ Gauss.noisy Y s i ^ a i)
      (fun i ↦ by simpa only [Nat.mul_one] using (h i).pow (a i))
    exact ((constant 0 _).mul hh).mono (by rw [zero_add]; exact le_totalDegree ha)
  intro a ha
  conv at ha => rw [as_sum f]
  rw [map_sum,coeff_sum] at ha
  obtain ⟨b,hb,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact he b hb a hne

end Limited

theorem slope_le [Fintype J] [DecidableEq J] (Y : I → MvPolynomial U K) (s : K)
    (f : J → MvPolynomial I K) (e : J → U ⊕ I →₀ ℕ)
    (h : (minor Y s f e).det ≠ 0) : slope e ≤ ∑ j, (f j).totalDegree := by
  classical
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hterm := right_ne_zero_of_mul hs
  rw [← Equiv.sum_comp σ (fun i ↦ (f i).totalDegree)]
  exact Finset.sum_le_sum fun i hi ↦ Limited.noisy Y s (f (σ i)) (e i)
    (Finset.prod_ne_zero_iff.mp hterm i hi)

end Weighted.Gauss

end

/-!
# Sharp bounds for the minor score

The maximum lies between the baseline and the baseline times the
scale raised to the sum of the basis degrees. For a fixed basis this
already bounds the number of integral improvements.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Matrix Module WeightedCube.Minor
open scoped Classical

variable {K Γ U I J : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) [Fintype J] [DecidableEq J]
    {L : Submodule K (MvPolynomial I K)} (b : Basis J K L)
    (Y : I → MvPolynomial U K)

theorem attain_minor {s : K} (hs : s ≠ 0) :
    ∃ e : J → U ⊕ I →₀ ℕ,
      (minor Y s (L.subtype ∘ b) e).det ≠ 0 ∧
      measure u b (noisy Y s) = u (minor Y s (L.subtype ∘ b) e).det := by
  have hi := matrix_indep b _ (independent_noise Y hs)
  obtain ⟨p,hp⟩ := exists_optimal (order u) _ hi
  exact ⟨fun i ↦ (p i).val,optimal_ne_zero (order_compares u) hi hp,score_eq u _ hp⟩

theorem minor_le (s : K) (e : J → U ⊕ I →₀ ℕ) :
    u (minor Y s (L.subtype ∘ b) e).det ≤ measure u b (noisy Y s) := by
  let M := minor Y s (L.subtype ∘ b) e
  by_cases hz : M.det = 0
  · change u M.det ≤ _
    rw [hz,u.map_zero]
    exact zero_le'
  have he (j : J) : e j ∈ active b (noisy Y s) := by
    by_contra hn
    apply hz
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    by_contra h
    exact hn (active_subset b (noisy Y s) i (mem_support_iff.mpr h))
  let p : J → active b (noisy Y s) := fun i ↦ ⟨_,he i⟩
  exact Finset.le_sup (f := fun p ↦ u (cols (matrix b (noisy Y s)) p).det) (Finset.mem_univ p)

theorem norm_rename_right (U : Type) (p : MvPolynomial I K) :
    norm u (rename (Sum.inr (α := U)) p) = norm u p := by
  let δ := fun i : I ↦ (X (Sum.inr i) : MvPolynomial (U ⊕ I) u.integer)
  let ε : U ⊕ I → MvPolynomial I u.integer := Sum.elim (fun _ ↦ 0) X
  have hd : sub δ = rename Sum.inr := by
    apply algHom_ext
    intro i
    rw [sub_X,rename_X,inc]
    exact map_X _ _
  apply le_antisymm
  · rw [← hd]
    exact sub_le _ _
  · have h := sub_le ε (rename Sum.inr p)
    rw [sub_rename ε Sum.inr id (fun _ ↦ rfl),rename_id] at h
    exact h

end Weighted.Gauss

end

/-!
# The monomial score starts at one

In the additive convention this is the score interval from Section 11.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Matrix WeightedCube.Minor Module
open scoped Classical

variable {K Γ U I J : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ)

def std (K : Type) [Field K] (S : Set (I →₀ ℕ)) :
    Basis S K (restrictSupport K S) := basisRestrictSupport K S

theorem std_apply (S : Set (I →₀ ℕ)) (i : S) :
    (std K S i).val = monomial i.val 1 := by
  change (↑((Finsupp.supportedEquivFinsupp (R := K) S).symm (Finsupp.single i (1 : K))) :
    (I →₀ ℕ) →₀ K) = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

end Weighted.Gauss

end

/-!
# Sparse charts retaining the full independent noise

The only use of an infinite residue field below is to pick an actual
point from the open subset given by Data.sparse_open. The numerical
search uses the lower-degree open condition on full minors.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Module Set
open scoped Classical

variable {K Γ k U I J : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (Y : I → MvPolynomial U K)

def fixed (v : Set U) (x : v → u.integer) (j : U) : MvPolynomial U u.integer :=
  if h : j ∈ v then C (x ⟨j,h⟩) else X j

theorem keep_fixed (v : Set (U ⊕ I)) (x : v → u.integer) :
    partialFreeze v x (Set.range Sum.inl) =
      keep I (fixed (Sum.inl ⁻¹' v) (fun j ↦ x ⟨Sum.inl j.val,j.property⟩)) := by
  funext j
  cases j with
  | inl i =>
    by_cases h : Sum.inl i ∈ v
    · simp [partialFreeze,h,keep,fixed]
    · simp [partialFreeze,h,keep,fixed]
  | inr i => simp [partialFreeze,keep]

theorem Data.pick_open [Infinite k] {a : MvPolynomial U k} (ha : a ≠ 0) :
    ∃ x : U → u.integer, aeval (r.red ∘ x) a ≠ 0 := by
  by_contra! h
  apply ha
  apply MvPolynomial.funext
  intro x
  choose y hy using fun i ↦ r.onto (x i)
  rw [map_zero]
  have hv := h y
  rw [show r.red ∘ y = x from funext hy] at hv
  exact hv

include r in
theorem Data.sparse_keep [Finite U] [Finite I] [Infinite k] (s : K) :
    ∃ (v : Set U) (x : v → u.integer), Cardinal.mk (↥vᶜ) ≤ Cardinal.mk I ∧
      ∀ f : MvPolynomial I K,
      norm u (aeval (noisy (sub (fixed v x) ∘ Y) s) f) = norm u (aeval (noisy Y s) f) := by
  obtain ⟨v,hv,a,ha,hopen⟩ := r.sparse_open (noisy Y s)
  obtain ⟨x,hx⟩ := r.pick_open ha
  let w := (Sum.inl : U → U ⊕ I) ⁻¹' v
  let y := fun i : w ↦ x ⟨.inl i.val,i.property⟩
  have hle : Cardinal.mk (↥wᶜ) ≤ Cardinal.mk (↥vᶜ) := by
    let f : (↥wᶜ) → (↥vᶜ) := fun i ↦ ⟨.inl i.val,i.property⟩
    exact Cardinal.mk_le_of_injective (f := f)
      (fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
  refine ⟨w,y,hle.trans hv,fun f ↦ ?_⟩
  have h := hopen x hx (Set.range Sum.inl) f
  rw [keep_fixed,← AlgHom.comp_apply,sub_aeval,noisy_sub] at h
  exact h

include r in
theorem Data.sparse_measure [Finite U] [Finite I] [Infinite k]
    [Fintype J] [DecidableEq J] {L : Submodule K (MvPolynomial I K)}
    (b : Basis J K L) {s : K} (hs : s ≠ 0) :
    ∃ (v : Set U) (x : v → u.integer), Cardinal.mk (↥vᶜ) ≤ Cardinal.mk I ∧
      measure u b (noisy Y s) = measure u b (noisy (sub (fixed v x) ∘ Y) s) ∧
      ∀ t : K, u s ≤ u t → ∀ f : MvPolynomial I K,
      norm u (aeval (noisy (sub (fixed v x) ∘ Y) t) f) = norm u (aeval (noisy Y t) f) := by
  obtain ⟨v,x,hv,he⟩ := r.sparse_keep Y s
  refine ⟨v,x,hv,?_,fun t ht ↦ coarsen _ _ ht he⟩
  exact (measure_eq_iff _ _ _ _ (independent_noise _ hs) (independent_noise _ hs)
    (fun f _ ↦ (he f).le)).mpr (fun f _ ↦ he f)

end Weighted.Gauss

end

/-!
# From the sample of a precision interval to its endpoints

We use the multiplicative valuation, so the midpoint identity for a
single minor is a geometric-mean identity. The maximum of the minors
satisfies the inequality in the correct direction. If the large chart
has a common maximizing minor at both endpoints, equality of the
nested scores at the midpoint forces equality at both ends.
-/

noncomputable section
namespace Weighted.Gauss

open MvPolynomial Matrix Module
variable {K Γ U V I J : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} [Fintype J] [DecidableEq J]
    {L : Submodule K (MvPolynomial I K)} (b : Basis J K L)
    (Y : I → MvPolynomial U K) {a s t : K}

def Wins (u : Valuation K Γ) (b : Basis J K L) (Y : I → MvPolynomial U K)
    (t : K) (e : J → U ⊕ I →₀ ℕ) :=
  measure u b (noisy Y t) = u (minor Y t (L.subtype ∘ b) e).det

omit [DecidableEq J] in
theorem midpoint_power (h : u s ^ 2 = u a * u t) (g : Γ) (j : ℕ) :
    (g * u s ^ j)^2 = (g * u a ^ j)*(g * u t ^ j) := by
  rw [mul_pow,pow_right_comm,h,mul_pow,pow_two g,mul_mul_mul_comm]

theorem minor_midpoint (h : u s ^ 2 = u a * u t) (e : J → U ⊕ I →₀ ℕ) :
    u (minor Y s (L.subtype ∘ b) e).det ^ 2 =
      u (minor Y a (L.subtype ∘ b) e).det * u (minor Y t (L.subtype ∘ b) e).det := by
  rw [minor_scale Y s,minor_scale Y a,minor_scale Y t,u.map_mul,u.map_mul,u.map_mul,
    u.map_pow,u.map_pow,u.map_pow]
  exact midpoint_power h _ _

theorem midpoint_le (hs : s ≠ 0) (h : u s ^ 2 = u a * u t) :
    measure u b (noisy Y s) ^ 2 ≤ measure u b (noisy Y a) * measure u b (noisy Y t) := by
  obtain ⟨e,_,he⟩ := attain_minor u b Y hs
  rw [he,minor_midpoint b Y h]
  exact mul_le_mul' (minor_le u b Y a e) (minor_le u b Y t e)

theorem midpoint_eq (hs : s ≠ 0) (h : u s ^ 2 = u a * u t)
    {e : J → U ⊕ I →₀ ℕ} (ha : Wins u b Y a e) (ht : Wins u b Y t e) :
    measure u b (noisy Y s) ^ 2 = measure u b (noisy Y a) * measure u b (noisy Y t) := by
  refine (midpoint_le b Y hs h).antisymm ?_
  rw [ha,ht,← minor_midpoint b Y h]
  exact pow_le_pow_left₀ zero_le' (minor_le u b Y s e) _

omit [DecidableEq J] in
theorem ends {x y c d : Γ} (hx : 0 < x) (hy : 0 < y)
    (hc : c ≤ x) (hd : d ≤ y) (h : x*y ≤ c*d) : x = c ∧ y = d :=
  ⟨((mul_le_mul_iff_of_pos_right hy).mp
    (h.trans (mul_le_mul_of_nonneg_left hd zero_le'))).antisymm hc,
   ((mul_le_mul_iff_of_pos_left hx).mp
    (h.trans (mul_le_mul_of_nonneg_right hc zero_le'))).antisymm hd⟩

theorem endpoint (δ : U → MvPolynomial V u.integer)
    (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (h : u s ^ 2 = u a * u t)
    {e : J → U ⊕ I →₀ ℕ} (h₁ : Wins u b Y a e) (h₂ : Wins u b Y t e)
    (he : measure u b (noisy Y s) = measure u b (noisy (sub δ ∘ Y) s)) :
    measure u b (noisy Y a) = measure u b (noisy (sub δ ∘ Y) a) ∧
    measure u b (noisy Y t) = measure u b (noisy (sub δ ∘ Y) t) := by
  have hl (x : K) (hx : x ≠ 0) :
      measure u b (noisy (sub δ ∘ Y) x) ≤ measure u b (noisy Y x) :=
    measure_le u b _ _ (independent_noise Y hx) (fun p _ ↦ noisy_le Y δ x p)
  refine ends (measure_pos u b (noisy Y a) (independent_noise Y ha))
    (measure_pos u b (noisy Y t) (independent_noise Y ht)) (hl a ha) (hl t ht) ?_
  rw [← midpoint_eq b Y hs h h₁ h₂,he]
  exact midpoint_le _ _ hs h

end Weighted.Gauss

end

/-!
# Actual pivot rows as the precision varies

A fixed ordered column list e defines the normalization. Its ith row
is the same test up to the inverse scale raised to the noise degree of
the ith pivot. Optimality implies integrality of every coefficient, by
Cramer's rule. The row expansion formula applies to every bounded test.
-/

noncomputable section
namespace Weighted.Gauss
open MvPolynomial Matrix Module

variable {K Γ U I J : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} [Fintype J] [DecidableEq J]
    {L : Submodule K (MvPolynomial I K)} (b : Basis J K L)
    (Y : I → MvPolynomial U K) (e : J → U ⊕ I →₀ ℕ) {s : K}

def frame (s : K) (i : J) : L :=
  testRow b ((minor Y s (L.subtype ∘ b) e)⁻¹ i)

theorem Wins.ne_zero (hs : s ≠ 0) (h : Wins u b Y s e) :
    (minor Y s (L.subtype ∘ b) e).det ≠ 0 := by
  have hp := measure_pos u b _ (independent_noise Y hs)
  rw [h] at hp
  exact u.pos_iff.mp hp

theorem minor_factor (s : K) :
    minor Y s (L.subtype ∘ b) e =
      minor Y 1 (L.subtype ∘ b) e * diagonal (fun j ↦ s^amount flag (e j)) := by
  ext i j
  rw [Matrix.mul_diagonal]
  exact noisy_coeff _ _ _ _

theorem frame_scale (hs : s ≠ 0)
    (he : (minor Y 1 (L.subtype ∘ b) e).det ≠ 0) (i : J) :
    frame b Y e s i = (s ^ amount flag (e i))⁻¹ • frame b Y e 1 i := by
  let M := minor Y 1 (L.subtype ∘ b) e
  let z := fun j ↦ (s ^ amount flag (e j))⁻¹
  have h : (minor Y s (L.subtype ∘ b) e)⁻¹ = diagonal z * M⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [minor_factor]
    change (diagonal z * M⁻¹) * (M * _) = _
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (diagonal z) M⁻¹ M,Matrix.nonsing_inv_mul M
      (isUnit_iff_ne_zero.mpr he), Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp [z,hs]
  unfold frame testRow
  rw [h,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul,smul_smul]

theorem frame_pivot (h : (minor Y s (L.subtype ∘ b) e).det ≠ 0) (i j : J) :
    coeff (e j) (aeval (noisy Y s) (frame b Y e s i).val) = if i = j then 1 else 0 := by
  let A := minor Y s (L.subtype ∘ b) e
  rw [frame,testRow_coeff]
  change (A⁻¹ * A) i j = _
  rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h), Matrix.one_apply]

theorem frame_Cramer (h : (minor Y s (L.subtype ∘ b) e).det ≠ 0)
    (i : J) (a : U ⊕ I →₀ ℕ) :
    (minor Y s (L.subtype ∘ b) e).det * coeff a (aeval (noisy Y s) (frame b Y e s i).val) =
      (minor Y s (L.subtype ∘ b) (Function.update e i a)).det := by
  let A := minor Y s (L.subtype ∘ b) e
  let v : J → K := fun j ↦ coeff a (values b (noisy Y s) j)
  have he : minor Y s (L.subtype ∘ b) (Function.update e i a) = A.updateCol i v := by
    ext j l
    by_cases hl : l = i
    · subst l; simp [minor,v,values]
    · simp [minor,A,hl,Function.update_of_ne]
  rw [he,frame,testRow_coeff]
  have H := congrFun (A.det_smul_inv_mulVec_eq_cramer v (isUnit_iff_ne_zero.mpr h)) i
  rw [Matrix.cramer_apply] at H
  exact H

theorem frame_integral (hs : s ≠ 0) (h : Wins u b Y s e) (i : J) :
    norm u (aeval (noisy Y s) (frame b Y e s i).val) ≤ 1 := by
  have he := Wins.ne_zero b Y e hs h
  rw [norm_le_iff]
  intro a
  apply (mul_le_mul_iff_of_pos_left (u.pos_iff.mpr he)).mp
  rw [← u.map_mul,frame_Cramer b Y e he,mul_one,← h]
  exact minor_le u b Y s _

theorem frame_unit (hs : s ≠ 0) (h : Wins u b Y s e) (i : J) :
    norm u (aeval (noisy Y s) (frame b Y e s i).val) = 1 := by
  refine (frame_integral b Y e hs h i).antisymm ?_
  have hc := coeff_le u (aeval (noisy Y s) (frame b Y e s i).val) (e i)
  rwa [frame_pivot b Y e (Wins.ne_zero b Y e hs h),if_pos rfl,u.map_one] at hc

theorem frame_expand (h : (minor Y s (L.subtype ∘ b) e).det ≠ 0) (f : L) :
    f = ∑ i, coeff (e i) (aeval (noisy Y s) f.val) • frame b Y e s i := by
  let A := minor Y s (L.subtype ∘ b) e
  let c := fun i ↦ b.repr f i
  let v := fun i ↦ coeff (e i) (aeval (noisy Y s) f.val)
  have he : c ᵥ* A = v := by
    ext i
    have hm := testRow_coeff b (noisy Y s) c (e i)
    rw [show testRow b c = f from b.sum_repr f] at hm
    exact hm.symm
  have hv : v ᵥ* A⁻¹ = c := by
    rw [← he, vecMul_vecMul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h),vecMul_one]
  change f = ∑ i, v i • ∑ j, A⁻¹ i j • b j
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  change f = ∑ j, (v ᵥ* A⁻¹) j • b j
  rw [hv]
  exact (b.sum_repr f).symm

end Weighted.Gauss

end
