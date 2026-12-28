import WeightedEdmonds.Cube.OpenSets
import WeightedEdmonds.Cube.Taylor

/-!
# Selecting a pivot block from sparse residual derivatives

A nonzero residual row inside every sufficiently large set of coordinates
implies that the complement of a maximal column basis has size at most R.
The inverse of an integral pivot block with unit determinant is integral.
Extending by zero rows gives the contraction used below.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Minor

variable {I J T K L : Type*} [Field K] [Field L] {O : Subring L}
    {R N D M : ℕ} {s : L}

/-- The residual matrix contains a nonzero row supported inside every
subset of cardinality greater than R. -/
def Sparse (A : Matrix T I K) (R : ℕ) : Prop :=
  ∀ S : Set I, R < Nat.card S → ∃ t, A.row t ≠ 0 ∧ ∀ i ∉ S, A t i = 0

section Rows

variable [Fintype J] [DecidableEq J]

theorem pivots_injective (A : Matrix J I K) (p : J → I) (hp : (cols A p).det ≠ 0) :
    Function.Injective p := by
  intro i j hij
  by_contra h
  apply hp
  apply Matrix.det_zero_of_column_eq h
  intro k
  change A k (p i) = A k (p j)
  rw [hij]

theorem sparse_bound (A : Matrix T I K) (h : Sparse A R)
    (B : Matrix J I K) (hsp : Submodule.span K (Set.range B.row) =
      Submodule.span K (Set.range A.row)) (p : J → I) (hp : (cols B p).det ≠ 0) :
    Nat.card ((Set.range p)ᶜ : Set I) ≤ R := by
  by_contra! hc
  obtain ⟨t,ht,hzero⟩ := h _ hc
  have ht' : A.row t ∈ Submodule.span K (Set.range B.row) := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp ht'
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hp
  have hc0 : ∀ j, c j = 0 := by
    apply Fintype.linearIndependent_iff.mp hli c
    funext a
    have ha := congrFun he (p a)
    have hz := hzero (p a) (Set.notMem_compl_iff.mpr (Set.mem_range_self _))
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,cols,Matrix.submatrix_apply,
      Matrix.row,id_eq,hz] using ha
  apply ht
  rw [← he]
  simp only [hc0,zero_smul,Finset.sum_const_zero]

end Rows

section Inverse

variable [Fintype J] [DecidableEq J] [DecidableEq I]

/-- Coordinates of the inverse on the selected rows, extended by zeros. -/
def extend (p : J → I) (A : Matrix J J O) (i : I) (j : J) : O := by
  classical
  exact if h : i ∈ Set.range p then A⁻¹ h.choose j else 0

theorem extend_on {p : J → I} (hp : Function.Injective p) (A : Matrix J J O)
    (a j : J) : extend p A (p a) j = A⁻¹ a j := by
  have h : p a ∈ Set.range p := Set.mem_range_self _
  rw [extend,dif_pos h,hp h.choose_spec]

theorem extend_off {p : J → I} {i : I} (hi : i ∉ Set.range p) (A : Matrix J J O)
    (j : J) : extend p A i j = 0 := by
  rw [extend,dif_neg hi]

theorem inverse_on (p : J → I) (hp : Function.Injective p)
    (A : Matrix J J O) (hA : IsUnit A.det)
    (f : J → MvPolynomial I L) (hf : ∀ j a, (A j a : L) = s * jac (f j) (p a))
    (i a : I) (ha : a ∉ ((Set.range p)ᶜ : Set I)) :
    (∑ j, s * (extend p A i j : L) * jac (f j) a) = if i = a then 1 else 0 := by
  obtain ⟨b,rfl⟩ := Set.notMem_compl_iff.mp ha
  by_cases hi : i ∈ Set.range p
  · obtain ⟨c,rfl⟩ := hi
    have he : (∑ j, (A⁻¹ c j : L) * (A j b : L)) = if c = b then 1 else 0 := by
      have hh := congrArg (fun M : Matrix J J O => O.subtype (M c b))
        (Matrix.nonsing_inv_mul A hA)
      simpa only [Matrix.mul_apply,Matrix.one_apply,map_sum,map_mul,apply_ite O.subtype,
        map_zero,map_one,Subring.subtype_apply] using hh
    rw [show (if p c = p b then (1 : L) else 0) = (if c = b then 1 else 0) by
      simp only [hp.eq_iff], ← he]
    apply Finset.sum_congr rfl
    intro j _
    rw [extend_on hp,hf]
    ring
  · have hn : i ≠ p b := fun he => hi ⟨b,he.symm⟩
    simp [extend_off hi,hn]

end Inverse

section Selection

variable [Fintype I] [Fintype T]

/-- Representative theorem from local sparse tests. The matrix A is the
integral scaled Jacobian and π is the unit-detecting residue map. -/
theorem representatives_of_sparse (B : Filtration I O) (π : O →+* K)
    (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hN : 1 ≤ N) (hM : N ^ D ≤ M)
    (f : T → MvPolynomial I L)
    (hz : ∀ t, coeff 0 (f t) = 0)
    (hf : ∀ t, B.TaylorBound s N (f t))
    (A : Matrix T I O) (hA : ∀ t i, (A t i : L) = s * jac (f t) i)
    (h : Sparse (A.map π) R) :
    ∃ W : Submodule L (I → L), Module.finrank L W ≤ (R+D).choose D - 1 ∧
      ∀ a : Index I D → L, (∀ p ∈ B.layer M, functional a p ∈ O) →
        ∃ z ∈ W, ∃ δ : I → O, ∀ i, z i = functional a (X i) + s * (δ i : L) := by
  classical
  obtain ⟨J,r,hr,hspan,hlin⟩ := exists_linearIndependent' K (A.map π).row
  haveI : Finite J := Finite.of_injective r hr
  letI := Fintype.ofFinite J
  let A' := A.submatrix r id
  have hi : LinearIndependent K (A'.map π).row := hlin
  obtain ⟨p,hp⟩ := (independent_iff_minor _).mp hi
  have hR := sparse_bound _ h (A'.map π) hspan p hp
  let C₀ := cols A' p
  have hC : IsUnit C₀.det := by
    apply (hπ _).mp
    rw [π.map_det]
    exact hp
  let P : Pivot I J L := {
    f := f ∘ r
    V := fun i j => s * (extend p C₀ i j : L)
    free := (Set.range p)ᶜ
    zero := fun j => hz (r j)
    fixed := fun i hi j => by rw [extend_off hi,Subring.coe_zero,mul_zero]
    inverse := inverse_on p (pivots_injective _ p hp) C₀ hC (f ∘ r)
      (fun j a => hA (r j) (p a)) }
  exact P.representatives B hN hM hR (fun j => hf (r j))
    (fun i j => ⟨extend p C₀ i j,rfl⟩)

end Selection

end WeightedCube.Jet

end

/-!
# The scalar test lattice on a noisy chart

The vector y contains the independent noise and the chart variables in
the extension field L. Scalar tests are polynomials over K. Integral
linear combinations are taken only after evaluating the integrality of
the original scalar tests. The stability hypothesis is precisely the
scaled Hasse inequality for those tests.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I T K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}

structure Chart (I K : Type*) {L : Type*} [Field K] [Field L] (O : Subring L) where
  ι : K →+* L
  y : I → L
  s : K
  stable : ∀ p : MvPolynomial I K, eval₂Hom ι y p ∈ O →
    ∀ d, eval₂Hom ι y (coeff d (taylor s p)) ∈ O

namespace Chart

variable (A : Chart I K O) {n m N D R M : ℕ}

def Test (n : ℕ) (p : MvPolynomial I K) : Prop :=
  p.totalDegree ≤ n ∧ eval₂Hom A.ι A.y p ∈ O

def generators (n : ℕ) : Set (MvPolynomial I L) :=
  center A.ι A.y '' {p | A.Test n p}

def layer (n : ℕ) : Submodule O (MvPolynomial I L) :=
  Submodule.span O (A.generators n)

theorem test_mem {p : MvPolynomial I K} (hp : A.Test n p) : center A.ι A.y p ∈ A.layer n :=
  Submodule.subset_span ⟨p,hp,rfl⟩

theorem monotone : Monotone A.layer := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,⟨hp.1.trans h,hp.2⟩,rfl⟩

theorem one : 1 ∈ A.layer 0 := by
  have h : A.Test 0 1 := ⟨totalDegree_one.le,by rw [map_one]; exact O.one_mem⟩
  simpa only [map_one] using A.test_mem h

theorem mul {p q : MvPolynomial I L} (hp : p ∈ A.layer n) (hq : q ∈ A.layer m) :
    p*q ∈ A.layer (n+m) := by
  induction hp using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add p r _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul a p _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem p hp =>
    obtain ⟨f,hf,rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add q r _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul a q _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | mem q hq =>
      obtain ⟨g,hg,rfl⟩ := hq
      rw [← map_mul]
      apply A.test_mem
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hf.1 hg.1),?_⟩
      rw [map_mul]
      exact O.mul_mem hf.2 hg.2

def filtration : Filtration I O where
  layer := A.layer
  mono := A.monotone
  one := A.one
  mul := A.mul

theorem constant {x : L} (hx : x ∈ O) (n : ℕ) : C x ∈ A.layer n := by
  have h := A.filtration.scale ⟨x,hx⟩ A.one
  rw [mul_one] at h
  exact A.monotone (Nat.zero_le n) h

/-- Every scaled Hasse coefficient of a scalar test has a controlled
test degree, even when the original degree bound is not attained. -/
theorem coeff_test {p : MvPolynomial I K} (hp : A.Test n p) (d : I →₀ ℕ) :
    A.Test (n-size d) (coeff d (taylor A.s p)) := by
  refine ⟨?_,A.stable p hp.2 d⟩
  by_cases h : coeff d (taylor A.s p) = 0
  · simp [h]
  · have hb := (taylor_joint A.s p d h).trans hp.1
    omega

def centered (p : MvPolynomial I K) : MvPolynomial I L :=
  center A.ι A.y p - C (eval₂Hom A.ι A.y p)

@[simp] theorem centered_zero (p : MvPolynomial I K) : coeff 0 (A.centered p) = 0 := by
  rw [centered,coeff_sub,center_const,coeff_zero_C,sub_self]

theorem centered_taylor (p : MvPolynomial I K) (d : I →₀ ℕ) :
    coeff d (taylor (A.ι A.s) (A.centered p)) =
      center A.ι A.y (coeff d (taylor A.s p)) -
        coeff d (C (C (eval₂Hom A.ι A.y p))) := by
  rw [centered,map_sub,coeff_sub,center_taylor_coeff]
  simp only [taylor,eval₂Hom_C,RingHom.comp_apply]

theorem centered_bound {p : MvPolynomial I K} (hp : A.Test n p) :
    A.filtration.TaylorBound (A.ι A.s) n (A.centered p) := by
  classical
  intro d hd
  rw [mem_support_iff,A.centered_taylor,coeff_C] at hd
  rw [A.centered_taylor,coeff_C]
  by_cases h : d = 0
  · subst d
    rw [if_pos rfl]
    exact ⟨by simp,Submodule.sub_mem _ (A.test_mem (A.coeff_test hp 0))
      (A.constant hp.2 _)⟩
  · rw [if_neg (Ne.symm h),sub_zero] at hd ⊢
    have hn : coeff d (taylor A.s p) ≠ 0 := by
      intro he
      rw [he,map_zero] at hd
      exact hd rfl
    have hb := (taylor_joint A.s p d hn).trans hp.1
    exact ⟨by omega,A.test_mem (A.coeff_test hp d)⟩

/-- Scaled ordinary derivatives before reduction. -/
def gradient {p : MvPolynomial I K} (hp : A.Test n p) (i : I) : O :=
  ⟨eval₂Hom A.ι A.y (coeff (Finsupp.single i 1) (taylor A.s p)),
   A.stable _ hp.2 _⟩

theorem gradient_eq {p : MvPolynomial I K} (hp : A.Test n p) (i : I) :
    (A.gradient hp i : L) = A.ι A.s * jac (A.centered p) i := by
  classical
  rw [← taylor_jac,A.centered_taylor,coeff_C]
  have hn : (0 : I →₀ ℕ) ≠ Finsupp.single i 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [if_neg hn,sub_zero,center_const]
  rfl

variable [Fintype I]

/-- It suffices to impose the bounds on original scalar tests. -/
def Bounded (M : ℕ) (a : Index I D → L) : Prop :=
  ∀ p, A.Test M p → functional a (center A.ι A.y p) ∈ O

theorem bounded_layer {a : Index I D → L} (ha : A.Bounded M a)
    {p : MvPolynomial I L} (hp : p ∈ A.layer M) : functional a p ∈ O := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨f,hf,rfl⟩ := hp
    exact ha _ hf
  | zero => simp [functional]
  | add p q _ _ hp hq => rw [functional_add]; exact O.add_mem hp hq
  | smul x p _ hp =>
    rw [Subring.smul_def,smul_eq_C_mul,functional_C_mul]
    exact O.mul_mem x.2 hp

/-- The coordinate values of bounded positive-order functionals. -/
def Lambda (D M : ℕ) : Set (I → L) :=
  {u | ∃ a : Index I D → L, A.Bounded M a ∧ ∀ i, u i = functional a (X i)}

variable [Fintype T]

def rows {f : T → MvPolynomial I K} (hf : ∀ t, A.Test N (f t)) : Matrix T I O :=
  Matrix.of fun t i => A.gradient (hf t) i

/-- A common representative subspace for the entire set Lambda. The bound
N^D on the filtration index is sufficient and hence also allows larger M. -/
theorem representatives (π : O →+* F) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hN : 1 ≤ N) (hM : N ^ D ≤ M)
    {f : T → MvPolynomial I K} (hf : ∀ t, A.Test N (f t))
    (h : Sparse ((A.rows hf).map π) R) :
    ∃ W : Submodule L (I → L), Module.finrank L W ≤ (R+D).choose D - 1 ∧
      ∀ u ∈ A.Lambda D M, ∃ z ∈ W, ∃ δ : I → O,
        ∀ i, z i = u i + A.ι A.s * (δ i : L) := by
  obtain ⟨W,hW,hrep⟩ := representatives_of_sparse A.filtration π hπ hN hM
    (A.centered ∘ f) (fun t => A.centered_zero (f t)) (fun t => A.centered_bound (hf t))
    (A.rows hf) (fun t i => A.gradient_eq (hf t) i) h
  refine ⟨W,hW,?_⟩
  rintro u ⟨a,ha,he⟩
  obtain ⟨z,hz,δ,hδ⟩ := hrep a (fun _ hp => A.bounded_layer ha hp)
  exact ⟨z,hz,δ,fun i => by rw [he,hδ]⟩

end Chart

end WeightedCube.Jet

end

/-!
# Bounds on the finite-order functionals

All coefficients in a bounded functional are integral when the original
center is integral and M covers its jet order. The coordinate image lies
between the full integral module and its multiple by the noise scale.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I K L : Type*} [Field K] [Field L] {O : Subring L}
    [Fintype I] {D M : ℕ}

theorem functional_monomial (a : Index I D → L) (b : Index I D) (x : L) :
    functional a (monomial b.d x) = a b * x := by
  classical
  unfold functional
  rw [Finset.sum_eq_single b]
  · rw [coeff_monomial,if_pos rfl]
  · intro c _ hc
    have hn : b.d ≠ c.d := fun he => hc (Index.ext he.symm)
    rw [coeff_monomial,if_neg hn,mul_zero]
  · simp

namespace Chart

variable (A : Chart I K O)

omit [Fintype I] in
/-- An integral center puts the centered coordinates in level one. -/
theorem var_mem (hy : ∀ i, A.y i ∈ O) (i : I) : X i ∈ A.layer 1 := by
  have h : A.Test 1 (X i) :=
    ⟨(totalDegree_X _).le,by rw [eval₂Hom_X']; exact hy i⟩
  have hm := A.test_mem h
  rw [center,eval₂Hom_X'] at hm
  have hz := Submodule.sub_mem _ hm (A.constant (hy i) 1)
  rw [add_sub_cancel_left] at hz
  exact hz

omit [Fintype I] in
theorem monomial_mem (hy : ∀ i, A.y i ∈ O) (d : I →₀ ℕ) :
    monomial d 1 ∈ A.layer (size d) := by
  have h := A.filtration.powers (A.var_mem hy) d
  rw [Nat.mul_one] at h
  rw [monomial_eq,map_one,one_mul]
  exact h

end Chart

end WeightedCube.Jet

end

/-!
# Independent noise and scaled Hasse tests

A chart is specified by a scalar embedding, a reference point b, a noise
scale s and a noisy point y with the Gauss property. The two Gauss
conditions concern only scalar tests. They assert that integrality and
the attainment of a unit coefficient can be tested coefficientwise in
the independent noise variables. They imply scaled Hasse stability and
the nonzero sparse derivative condition.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I T K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}

/-- Add independent noise of scale s to a reference scalar tuple. -/
def noise (ι : K →+* L) (b : I → L) (s : K) : MvPolynomial I K →+* MvPolynomial I L :=
  eval₂Hom (C.comp ι) (fun i => C (b i) + C (ι s) * X i)

theorem noise_const (ι : K →+* L) (b : I → L) (s : K) (p : MvPolynomial I K) :
    coeff 0 (noise ι b s p) = eval₂Hom ι b p := by
  change constantCoeff _ = _
  unfold noise
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,RingHom.comp_apply,constantCoeff_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X',map_add,
      map_mul,constantCoeff_C,constantCoeff_X,mul_zero,add_zero]

theorem noise_degree [Fintype I] (ι : K →+* L) (b : I → L) (s : K)
    (p : MvPolynomial I K) (i : I) : degreeOf i (noise ι b s p) ≤ degreeOf i p := by
  classical
  let g := fun j => C (b j) + C (ι s) * X j
  have hg (j : I) : degreeOf i (g j) ≤ if i = j then 1 else 0 := by
    apply le_trans (degreeOf_add_le i _ _)
    rw [degreeOf_C]
    apply max_le (Nat.zero_le _)
    exact (degreeOf_C_mul_le _ i _).trans (degreeOf_X i j).le
  change degreeOf i (eval₂ (C.comp ι) g p) ≤ _
  rw [eval₂_eq']
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  apply (degreeOf_C_mul_le _ i _).trans
  apply (degreeOf_prod_le _ _ _).trans
  have hp : (∑ j, degreeOf i (g j ^ d j)) ≤ ∑ j, d j * (if i = j then 1 else 0) :=
    Finset.sum_le_sum fun j _ =>
      (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg j))
  apply hp.trans
  simpa [mul_ite] using monomial_le_degreeOf i hd

/-- Translating the noisy variables by a fresh tuple equals adding the
same fresh tuple at scale s before applying the noise map. -/
theorem noise_taylor (ι : K →+* L) (b : I → L) (s : K) (p : MvPolynomial I K) :
    MvPolynomial.map (noise ι b s) (taylor s p) = taylor 1 (noise ι b s p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [noise,taylor,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [noise,taylor,eval₂Hom_X',eval₂Hom_C,RingHom.comp_apply,map_add,map_C,
      map_mul,map_X,map_one,one_mul,add_assoc,mul_add]

theorem taylor_linear (p : MvPolynomial I L) (i : I) :
    coeff (Finsupp.single i 1) (taylor 1 p) = pderiv i p := by
  classical
  have hne : (0 : I →₀ ℕ) ≠ Finsupp.single i 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [taylor,eval₂Hom_C,RingHom.comp_apply,coeff_C,if_neg hne,pderiv_C]
  | add p q hp hq => rw [map_add,map_add,coeff_add,hp,hq]
  | mul_X p j hp =>
    have hz : coeff 0 (taylor 1 p) = p := by
      clear hp
      change constantCoeff _ = _
      unfold taylor
      induction p using MvPolynomial.induction_on with
      | C a => rw [eval₂Hom_C,RingHom.comp_apply,constantCoeff_C]
      | add p q hp hq => rw [map_add,map_add,hp,hq]
      | mul_X p j hp =>
        rw [map_mul,map_mul,hp,eval₂Hom_X',map_add,map_mul,constantCoeff_C,
          constantCoeff_X,mul_zero,add_zero]
    have he : taylor 1 (X j : MvPolynomial I L) = C (X j) + X j := by
      rw [taylor,eval₂Hom_X',map_one,map_one,one_mul]
    rw [map_mul,he,mul_add,coeff_add,mul_comm _ (C (X j)),coeff_C_mul,hp,coeff_mul_X',pderiv_mul]
    by_cases hij : i = j
    · subst j
      simp [hz,mul_comm,add_comm]
    · simp [pderiv_X_of_ne (Ne.symm hij),Ne.symm hij,mul_comm]

theorem noise_linear (ι : K →+* L) (b : I → L) (s : K)
    (p : MvPolynomial I K) (i : I) :
    noise ι b s (coeff (Finsupp.single i 1) (taylor s p)) =
      pderiv i (noise ι b s p) := by
  rw [← coeff_map,noise_taylor,taylor_linear]

theorem integral_taylor {p : MvPolynomial I L} (h : ∀ d, coeff d p ∈ O)
    (d e : I →₀ ℕ) : coeff e (coeff d (taylor 1 p)) ∈ O := by
  classical
  let P : MvPolynomial I O := ∑ a ∈ p.support, monomial a ⟨coeff a p,h a⟩
  let φ : MvPolynomial I O →+* MvPolynomial I (MvPolynomial I O) :=
    eval₂Hom (C.comp C) (fun i => C (X i) + X i)
  have hP : MvPolynomial.map O.subtype P = p := by
    unfold P
    rw [map_sum]
    simp only [map_monomial,Subring.subtype_apply]
    exact p.as_sum.symm
  have commute (Q : MvPolynomial I O) :
      taylor 1 (MvPolynomial.map O.subtype Q) =
        MvPolynomial.map (MvPolynomial.map O.subtype) (φ Q) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [taylor,φ,map_C,eval₂Hom_C,RingHom.comp_apply]
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,map_mul,hp]
      simp only [taylor,φ,map_X,eval₂Hom_X',map_add,map_C,map_one,one_mul]
  rw [← hP,commute,coeff_map,coeff_map]
  exact (coeff e (coeff d (φ P))).2

theorem noise_stable (ι : K →+* L) (b : I → L) (s : K)
    {p : MvPolynomial I K} (hp : ∀ d, coeff d (noise ι b s p) ∈ O)
    (d e : I →₀ ℕ) :
    coeff e (noise ι b s (coeff d (taylor s p))) ∈ O := by
  rw [← coeff_map,noise_taylor]
  exact integral_taylor hp d e

/-- Being the image of a unit of the specified integral subring. -/
def UnitAt (O : Subring L) (x : L) : Prop := ∃ a : O, IsUnit a ∧ x = a.val

theorem UnitAt.ne_zero {x : L} (h : UnitAt O x) : x ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  intro he
  exact ha.ne_zero (Subtype.ext he)

theorem UnitAt.iff (a : O) : UnitAt O a.val ↔ IsUnit a := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact (Subtype.ext he : a = b).symm ▸ hb
  · intro h
    exact ⟨a,h,rfl⟩

/-- The original tests have a coefficientwise Gauss criterion at y,
where b is the noiseless point. -/
structure Gauss (I K : Type*) {L : Type*} [Field K] [Field L] (O : Subring L) where
  ι : K →+* L
  b : I → L
  y : I → L
  s : K
  integral : ∀ p : MvPolynomial I K, eval₂Hom ι y p ∈ O ↔
    ∀ d, coeff d (noise ι b s p) ∈ O
  unit : ∀ p : MvPolynomial I K, eval₂Hom ι y p ∈ O →
    (UnitAt O (eval₂Hom ι y p) ↔ ∃ d, UnitAt O (coeff d (noise ι b s p)))

namespace Gauss

variable (G : Gauss I K O)

def chart : Chart I K O where
  ι := G.ι
  y := G.y
  s := G.s
  stable := fun p hp d => (G.integral _).mpr
    (noise_stable G.ι G.b G.s ((G.integral p).mp hp) d)

end Gauss

end WeightedCube.Jet

end

/-!
# Polynomial motions give bounded finite-order functionals

For a polynomial displacement p with p(0)=0, the coefficient of a fixed
external monomial in f(p) depends only on the jet of f through the total
degree of that monomial. A motion along the chart therefore gives a
coordinate vector in the same Lambda whenever the scalar test bounds
are preserved on the motion.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I J T K L : Type*} [Field K] [Field L] {O : Subring L}

namespace Order

theorem pow {p : MvPolynomial J L} (hp : Order 1 p) (n : ℕ) :
    Order n (p^n) := by
  induction n with
  | zero => exact all _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem prod (t : Finset T) (p : T → MvPolynomial J L) (a : T → ℕ)
    (h : ∀ i, Order (a i) (p i)) : Order (∑ i ∈ t, a i) (∏ i ∈ t, p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact all _
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

theorem monomial_subst {u : I → MvPolynomial J L} (hu : ∀ i, Order 1 (u i))
    (b : I →₀ ℕ) (x : L) : Order (size b) (subst u (monomial b x)) := by
  rw [subst,eval₂Hom_monomial]
  exact (prod b.support (fun i => u i ^ b i) b (fun i => (hu i).pow (b i))).mul_left _

end Order

variable {D M : ℕ} [Fintype I]

/-- The coefficients a_β of the finite-order functional. -/
def motionJet (u : I → MvPolynomial J L) (d : Index J D) (b : Index I D) : L :=
  coeff d.d (subst u (monomial b.d 1))

theorem zero_outside (a : Index I D → L) (b : I →₀ ℕ) (x : L)
    (h : b = 0 ∨ D < size b) : functional a (monomial b x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro c _
  have hn : b ≠ c.d := by
    intro he
    rw [he] at h
    exact h.elim c.ne (not_lt_of_ge c.le)
  rw [coeff_monomial,if_neg hn,mul_zero]

theorem motion_functional {u : I → MvPolynomial J L} (hu : ∀ i, Order 1 (u i))
    (d : Index J D) (p : MvPolynomial I L) :
    functional (motionJet u d) p = coeff d.d (subst u p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [functional_add,map_add,coeff_add,hp,hq]
  | monomial b x =>
    by_cases h : b = 0 ∨ D < size b
    · rw [zero_outside _ _ _ h]
      rcases h with h|h
      · subst b
        rw [← C_apply,subst_C,coeff_C,if_neg (Ne.symm d.ne)]
      · exact (Order.monomial_subst hu b x _ (lt_of_le_of_lt d.le h)).symm
    · let a : Index I D := ⟨b,fun he => h (.inl he),le_of_not_gt fun he => h (.inr he)⟩
      rw [functional_monomial _ a]
      have he : monomial a.d x = C x * monomial a.d 1 := by
        rw [C_mul_monomial,mul_one]
      change _ = coeff d.d (subst u (monomial a.d x))
      rw [he,map_mul,subst_C,coeff_C_mul,mul_comm]
      rfl

namespace Chart

variable (A : Chart I K O)

def delta (h : I → MvPolynomial J L) (i : I) : MvPolynomial J L :=
  h i - C (A.y i)

omit [Fintype I] in
theorem delta_center (h : I → MvPolynomial J L) (p : MvPolynomial I K) :
    subst (A.delta h) (center A.ι A.y p) = eval₂Hom (C.comp A.ι) h p := by
  unfold center
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply,subst_C,RingHom.comp_apply]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X',map_add,subst_C,subst_X,
      delta,add_sub_cancel]

/-- A positive-order coefficient vector of any motion on which all scalar
bounds persist gives an admissible vector from (18). -/
theorem motion_mem (h : I → MvPolynomial J L) (h0 : ∀ i, coeff 0 (h i) = A.y i)
    (hint : ∀ p, A.Test M p → ∀ d, coeff d (eval₂Hom (C.comp A.ι) h p) ∈ O)
    (d : Index J D) : (fun i => coeff d.d (h i)) ∈ A.Lambda D M := by
  classical
  have hz (i) : Order 1 (A.delta h i) := by
    rw [Order.one,delta,coeff_sub,h0,coeff_zero_C,sub_self]
  refine ⟨motionJet (A.delta h) d,?_,?_⟩
  · intro p hp
    rw [motion_functional hz,A.delta_center]
    exact hint p hp _
  · intro i
    rw [motion_functional hz,subst_X,delta,coeff_sub,coeff_C,if_neg (Ne.symm d.ne),sub_zero]

end Chart

end WeightedCube.Jet

end

/-!
# Finite-order representatives from multiaffine relations

The representative lemma starts with scalar multiaffine relations on arbitrarily large
subsets and a noisy Gauss chart. The proof selects a pivot block over
the integral ring, contracts the pivot coordinates, and counts the
remaining free jets.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}

theorem derivative_unit (g : MvPolynomial I L) {i : I} {d : I →₀ ℕ}
    (h : UnitAt O (coeff d g)) (hi : d i = 1) :
    ∃ e, UnitAt O (coeff e (pderiv i g)) := by
  classical
  have hm : i ∈ d.support := Finsupp.mem_support_iff.mpr (by rw [hi]; exact one_ne_zero)
  have he := euler_coeff g i d
  rw [mul_comm,coeff_mul_X',if_pos hm,hi,one_smul] at he
  exact ⟨_,he.symm ▸ h⟩

theorem derivative_forbidden (g : MvPolynomial I L) {i : I}
    (h : degreeOf i g = 0) : pderiv i g = 0 := by
  classical
  ext d
  let e := d + Finsupp.single i 1
  have he : coeff e g = 0 := by
    by_contra hn
    have hl := monomial_le_degreeOf i (mem_support_iff.mpr hn)
    simp [e,h] at hl
  have heuler := euler_coeff g i e
  rw [he,smul_zero,mul_comm,coeff_mul_X] at heuler
  rw [coeff_zero]
  exact heuler

theorem total_multiaffine [Fintype I] (p : MvPolynomial I K)
    (h : ∀ i, degreeOf i p ≤ 1) : totalDegree p ≤ Fintype.card I := by
  apply Finset.sup_le
  intro d hd
  have hs : size d ≤ ∑ _i ∈ d.support, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => (monomial_le_degreeOf i hd).trans (h i)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs.trans (Finset.card_le_univ _)

namespace Gauss

variable (G : Gauss I K O)

/-- A scalar relation, supported in S and normalized to have Gauss
value one after adding independent noise. -/
structure Relation (S : Set I) (p : MvPolynomial I K) : Prop where
  vanishes : eval₂Hom G.ι G.b p = 0
  unit : UnitAt O (eval₂Hom G.ι G.y p)
  multi : ∀ i, degreeOf i p ≤ 1
  support : ∀ i ∉ S, degreeOf i p = 0

variable [Fintype I] {S : Set I} {p : MvPolynomial I K}

theorem relation_test (h : G.Relation S p) : G.chart.Test (Fintype.card I) p := by
  refine ⟨total_multiaffine p h.multi,?_⟩
  change eval₂Hom G.ι G.y p ∈ O
  obtain ⟨a,_,he⟩ := h.unit
  rw [he]
  exact a.2

omit [Fintype I] in
theorem gradient_unit_iff {n : ℕ} (hp : G.chart.Test n p) (i : I) :
    IsUnit (G.chart.gradient hp i) ↔
      ∃ d, UnitAt O (coeff d (pderiv i (noise G.ι G.b G.s p))) := by
  rw [← UnitAt.iff,← noise_linear]
  exact G.unit _ (G.chart.stable p hp.2 _)

theorem relation_unit (h : G.Relation S p) :
    ∃ i, IsUnit (G.chart.gradient (G.relation_test h) i) := by
  obtain ⟨d,hd⟩ := (G.unit p (G.relation_test h).2).mp h.unit
  have hn : d ≠ 0 := by
    intro he
    rw [he,noise_const,h.vanishes] at hd
    exact hd.ne_zero rfl
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hn
  have hl := (monomial_le_degreeOf i (mem_support_iff.mpr hd.ne_zero)).trans
    ((noise_degree G.ι G.b G.s p i).trans (h.multi i))
  have h1 := Nat.le_antisymm hl (Nat.one_le_iff_ne_zero.mpr hi)
  exact ⟨i,(G.gradient_unit_iff _ i).mpr (derivative_unit _ hd h1)⟩

theorem relation_support (h : G.Relation S p) {i : I} (hi : i ∉ S) :
    ¬ IsUnit (G.chart.gradient (G.relation_test h) i) := by
  obtain hz := Nat.eq_zero_of_le_zero
    ((noise_degree G.ι G.b G.s p i).trans (h.support i hi).le)
  intro hu
  obtain ⟨d,hd⟩ := (G.gradient_unit_iff _ i).mp hu
  rw [derivative_forbidden _ hz,coeff_zero] at hd
  exact hd.ne_zero rfl

/-- The positive-order representative lemma. Every vector from a bounded
functional has an integral s-correction lying in the same space W. -/
theorem representatives (π : O →+* F) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    {D M R : ℕ} (hn : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M)
    (hs : ∀ S : Set I, R < Nat.card S → ∃ p, G.Relation S p) :
    ∃ W : Submodule L (I → L), Module.finrank L W ≤ (R+D).choose D - 1 ∧
      ∀ u ∈ G.chart.Lambda D M, ∃ z ∈ W, ∃ δ : I → O,
        ∀ i, z i = u i + G.ι G.s * (δ i : L) := by
  classical
  let T := {S : Set I // R < Nat.card S}
  choose f hf using fun t : T => hs t.val t.property
  have htest := fun t => G.relation_test (hf t)
  apply G.chart.representatives π hπ hn hM htest
  intro S hS
  let t : T := ⟨S,hS⟩
  refine ⟨t,?_,?_⟩
  · obtain ⟨i,hi⟩ := G.relation_unit (hf t)
    intro he
    exact (hπ _).mpr hi (congrFun he i)
  · intro i hi
    by_contra hne
    exact G.relation_support (hf t) hi ((hπ _).mp hne)

end Gauss

end WeightedCube.Jet

end
