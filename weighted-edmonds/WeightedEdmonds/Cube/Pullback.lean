import WeightedEdmonds.Cube.Charts

/-!
# Residues independent of auxiliary noise

The outer variables are the fresh noise tuple W, one for each generator.
A witness consists of a scalar bounded-degree test and an integral lift
whose reduction is independent of W. Every integral specialization of W
then gives the same reduction. This is a direct model of (19).
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial

variable {σ E K L : Type*} [Field K] [Field L] {O : Subring L}

def evaluate (s : L) (g : E → MvPolynomial σ L) :
    MvPolynomial E L →+* MvPolynomial E (MvPolynomial σ L) :=
  eval₂Hom (C.comp C) (fun i => C (g i) + C (C s) * X i)

def specialize {A : Type*} [CommRing A] (δ : E → MvPolynomial σ A) :
    MvPolynomial E (MvPolynomial σ A) →+* MvPolynomial σ A :=
  eval₂Hom (RingHom.id _) δ

theorem map_specialize {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (δ : E → MvPolynomial σ A) (p : MvPolynomial E (MvPolynomial σ A)) :
    MvPolynomial.map φ (specialize δ p) =
      specialize (fun i => MvPolynomial.map φ (δ i))
        (MvPolynomial.map (MvPolynomial.map φ) p) := by
  unfold specialize
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,map_C,eval₂Hom_C]; rfl
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,eval₂Hom_X',map_X,eval₂Hom_X']

theorem specialize_evaluate (s : L) (g δ : E → MvPolynomial σ L) (f : MvPolynomial E L) :
    specialize δ (evaluate s g f) = eval₂Hom C (fun i => g i + C s * δ i) f := by
  unfold specialize evaluate
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,RingHom.comp_apply,eval₂Hom_C,eval₂Hom_C]; rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X',map_add,map_mul,
      eval₂Hom_C,eval₂Hom_C,eval₂Hom_X']
    rfl

/-- An integral bounded-degree test with noise-independent reduction w. -/
def Witness (π : O →+* K) (s : L) (g : E → MvPolynomial σ L)
    (B : ℕ) (w : MvPolynomial σ K) : Prop :=
  ∃ f : MvPolynomial E L, f.totalDegree ≤ B ∧
    ∃ P : MvPolynomial E (MvPolynomial σ O),
      MvPolynomial.map (MvPolynomial.map O.subtype) P = evaluate s g f ∧
      MvPolynomial.map (MvPolynomial.map π) P = C w

def space (π : O →+* K) (s : L) (g : E → MvPolynomial σ L) (B : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K {w | Witness π s g B w}

variable {π : O →+* K} {s : L} {g : E → MvPolynomial σ L}
    {B : ℕ} {w : MvPolynomial σ K}

theorem Witness.lift (hw : Witness π s g B w) (δ : E → MvPolynomial σ O) :
    ∃ p : MvPolynomial σ O, MvPolynomial.map π p = w ∧
      ∃ f : MvPolynomial E L, f.totalDegree ≤ B ∧
        MvPolynomial.map O.subtype p = eval₂Hom C
          (fun i => g i + C s * MvPolynomial.map O.subtype (δ i)) f := by
  obtain ⟨f,hf,P,hP,hr⟩ := hw
  refine ⟨specialize δ P,?_,f,hf,?_⟩
  · rw [map_specialize,hr,specialize,eval₂Hom_C]
    rfl
  · rw [map_specialize,hP,specialize_evaluate]

theorem lift_span (hsurj : Function.Surjective π)
    (V : Submodule L (MvPolynomial σ L)) (δ : E → MvPolynomial σ O)
    (hV : ∀ f : MvPolynomial E L, f.totalDegree ≤ B →
      eval₂Hom C (fun i => g i + C s * MvPolynomial.map O.subtype (δ i)) f ∈ V)
    (hw : w ∈ space π s g B) :
    ∃ p : MvPolynomial σ O, MvPolynomial.map π p = w ∧ MvPolynomial.map O.subtype p ∈ V := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p,hp,f,hf,he⟩ := Witness.lift hw δ
    exact ⟨p,hp,he.symm ▸ hV f hf⟩
  | zero => exact ⟨0,map_zero _,by rw [map_zero]; exact Submodule.zero_mem _⟩
  | add w z _ _ hw hz =>
    obtain ⟨p,hp,hP⟩ := hw
    obtain ⟨q,hq,hQ⟩ := hz
    exact ⟨p+q,by rw [map_add,hp,hq],by rw [map_add]; exact Submodule.add_mem _ hP hQ⟩
  | smul x w _ hw =>
    obtain ⟨p,hp,hP⟩ := hw
    obtain ⟨a,ha⟩ := hsurj x
    refine ⟨C a * p,?_,?_⟩
    · rw [map_mul,map_C,ha,hp,smul_eq_C_mul]
    · rw [map_mul,map_C,← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hP

/-- A finite-dimensional space upstairs controls a residue subspace even
without any a priori finiteness assumption on the latter. -/
theorem dimension_lift (V : Submodule L (MvPolynomial σ L)) [Module.Finite L V]
    (W : Submodule K (MvPolynomial σ K))
    (hlift : ∀ w ∈ W, ∃ p : MvPolynomial σ O,
      MvPolynomial.map π p = w ∧ MvPolynomial.map O.subtype p ∈ V) :
    Module.Finite K W ∧ Module.finrank K W ≤ Module.finrank L V := by
  classical
  let T := Module.Basis.ofVectorSpaceIndex K W
  let b := Module.Basis.ofVectorSpace K W
  haveI : Finite T := by
    by_contra h
    letI : Infinite T := ⟨h⟩
    let n := Module.finrank L V + 1
    let e : Fin n ↪ T := ⟨fun i => Infinite.natEmbedding T i.val,
      (Infinite.natEmbedding T).injective.comp Fin.val_injective⟩
    choose p hp hV using fun i : Fin n => hlift (b (e i)).1 (b (e i)).2
    have hi : LinearIndependent K (fun i => MvPolynomial.map π (p i)) := by
      simp_rw [hp]
      exact (b.linearIndependent.comp e e.injective).map' W.subtype W.ker_subtype
    have hu := Lift.independent_lift O.subtype_injective p hi
    let v := fun i => (⟨MvPolynomial.map O.subtype (p i),hV i⟩ : V)
    have hv : LinearIndependent L v := LinearIndependent.of_comp V.subtype hu
    have hle := hv.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self _ hle
  haveI : Module.Finite K W := Module.Finite.of_basis b
  exact ⟨inferInstance,Lift.dimension_lift O.subtype_injective V W hlift⟩

theorem product_bound [Fintype E] {T : Type*} [Fintype T]
    (hsurj : Function.Surjective π) (p : T → MvPolynomial σ L)
    (h1 : 1 ∈ Submodule.span L (Set.range p)) (δ : E → MvPolynomial σ O)
    (hg : ∀ i, g i + C s * MvPolynomial.map O.subtype (δ i) ∈
      Submodule.span L (Set.range p)) :
    Module.Finite K (space π s g B) ∧
      Module.finrank K (space π s g B) ≤ Fintype.card T ^ B := by
  haveI : Module.Finite L (Product.space B p) :=
    Module.Finite.span_of_finite L (Set.finite_range (Product.family B p))
  have hl := dimension_lift (π := π) (Product.space B p) (space π s g B)
    (fun _ hw => lift_span hsurj _ δ (fun f hf => Product.test_mem p h1 _ hg f hf) hw)
  exact ⟨hl.1,hl.2.trans (Product.dimension B p)⟩

end WeightedCube.NoiseFree

end

/-!
# Changing generators and absorbing integral errors

If g' = A g + s δ, substitute A W - δ for the fresh noise on g'.
The exact observation becomes A(g+sW). A residue independent of the
noise is unchanged. This proves both generator independence and stability
under integral errors without a rank assumption on A.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial

variable {σ E T K L : Type*} [Field K] [Field L] {O : Subring L}

theorem substitution_degree (u : T → MvPolynomial E L) (h : ∀ i, (u i).totalDegree ≤ 1)
    (f : MvPolynomial T L) : (eval₂Hom C u f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [eval₂Hom_monomial,Finsupp.prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  apply le_trans _ (le_totalDegree hd)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (h i))

variable [Fintype E]

def compress (A : T → E → L) : MvPolynomial T L →+* MvPolynomial E L :=
  eval₂Hom C (fun i => ∑ j, C (A i j) * X j)

theorem compress_degree (A : T → E → L) (f : MvPolynomial T L) :
    (compress A f).totalDegree ≤ f.totalDegree := by
  apply substitution_degree
  intro i
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

/-- W' = A W - δ in the larger polynomial ring. -/
def change {R : Type*} [CommRing R] (A : T → E → R) (δ : T → MvPolynomial σ R) :
    MvPolynomial T (MvPolynomial σ R) →+* MvPolynomial E (MvPolynomial σ R) :=
  eval₂Hom C (fun i => (∑ j, C (C (A i j)) * X j) - C (δ i))

theorem map_change {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (A : T → E → R) (δ : T → MvPolynomial σ R) (P : MvPolynomial T (MvPolynomial σ R)) :
    MvPolynomial.map (MvPolynomial.map φ) (change A δ P) =
      change (fun i j => φ (A i j)) (fun i => MvPolynomial.map φ (δ i))
        (MvPolynomial.map (MvPolynomial.map φ) P) := by
  unfold change
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,map_C,map_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [map_X,eval₂Hom_X',map_sub,map_C,map_sum,map_mul]

theorem change_atom (s : L) (g : E → MvPolynomial σ L)
    (A : T → E → L) (δ g' : T → MvPolynomial σ L)
    (h : ∀ i, g' i = (∑ j, C (A i j) * g j) + C s * δ i) (i : T) :
    change A δ (evaluate s g' (X i)) = evaluate s g (compress A (X i)) := by
  unfold change evaluate compress
  simp only [eval₂Hom_X',eval₂Hom_C,RingHom.comp_apply,map_sum,map_mul,map_add,h,
    mul_sub,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  simp only [mul_left_comm (C (C s)),← mul_assoc]
  abel

theorem change_evaluate (s : L) (g : E → MvPolynomial σ L)
    (A : T → E → L) (δ g' : T → MvPolynomial σ L)
    (h : ∀ i, g' i = (∑ j, C (A i j) * g j) + C s * δ i) (f : MvPolynomial T L) :
    change A δ (evaluate s g' f) = evaluate s g (compress A f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [change,compress,evaluate,eval₂Hom_C,RingHom.comp_apply]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,change_atom s g A δ g' h]

/-- The list can change in length. No right inverse is needed. -/
theorem change_le (π : O →+* K) (s : L) (g : E → MvPolynomial σ L)
    (A : T → E → O) (δ : T → MvPolynomial σ O) (g' : T → MvPolynomial σ L)
    (h : ∀ i, g' i = (∑ j, C (A i j : L) * g j) +
      C s * MvPolynomial.map O.subtype (δ i)) (B : ℕ) :
    space π s g' B ≤ space π s g B := by
  apply Submodule.span_mono
  rintro w ⟨f,hf,P,hP,hr⟩
  refine ⟨compress (fun i j => (A i j : L)) f,(compress_degree _ _).trans hf,change A δ P,?_,?_⟩
  · rw [map_change,hP]
    exact change_evaluate s g _ _ _ h f
  · rw [map_change,hr,change,eval₂Hom_C]

theorem le_of_span (π : O →+* K) (s : L) (g : E → MvPolynomial σ L)
    (g' : T → MvPolynomial σ L)
    (h : ∀ i, g' i ∈ Submodule.span O (Set.range g)) (B : ℕ) :
    space π s g' B ≤ space π s g B := by
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun O).mp (h i)
  apply change_le π s g A (fun _ => 0)
  intro i
  simpa only [Subring.smul_def,smul_eq_C_mul,map_zero,mul_zero,add_zero] using (hA i).symm

theorem error_le (π : O →+* K) (s : L) (g g' : E → MvPolynomial σ L)
    (δ : E → MvPolynomial σ O)
    (h : ∀ i, g' i = g i + C s * MvPolynomial.map O.subtype (δ i)) (B : ℕ) :
    space π s g' B ≤ space π s g B := by
  classical
  apply change_le π s g (fun i j => if i = j then 1 else 0) δ
  intro i
  rw [h]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [if_neg (Ne.symm hji),Subring.coe_zero,map_zero,zero_mul]
  · simp

/-- A perturbed list need no longer generate the same integral module. -/
theorem eq_of_error (π : O →+* K) (s : L) (g g' : E → MvPolynomial σ L)
    (δ : E → MvPolynomial σ O)
    (h : ∀ i, g' i = g i + C s * MvPolynomial.map O.subtype (δ i)) (B : ℕ) :
    space π s g' B = space π s g B := by
  apply le_antisymm (error_le π s g g' δ h B)
  apply error_le π s g' g (fun i => -δ i)
  intro i
  rw [h,map_neg,mul_neg,add_neg_cancel_right]

end WeightedCube.NoiseFree

end

/-!
# Product bound from the representative theorem

An integral mask sends coefficient vectors to polynomials. Choosing zero
for discarded positions and the corresponding monomial for each retained
position implements restriction to those positions. The bound holds for any mask.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Jet

variable {σ I E K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}
    [Fintype I]

def project {A : Type*} [CommRing A] (mask : I → MvPolynomial σ A) :
    (I → A) →ₗ[A] MvPolynomial σ A where
  toFun u := ∑ i, C (u i) * mask i
  map_add' u v := by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,RingHom.id_apply,
      smul_eq_C_mul,Finset.mul_sum]

theorem project_map {A A' : Type*} [CommRing A] [CommRing A'] (ι : A →+* A')
    (mask : I → MvPolynomial σ A) (u : I → A) :
    MvPolynomial.map ι (project mask u) =
      project (fun i => MvPolynomial.map ι (mask i)) (fun i => ι (u i)) := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,map_C]

/-- Project a family of generators over the large field. -/
def generators (mask : I → MvPolynomial σ O) (u : E → I → L) : E → MvPolynomial σ L :=
  fun j => project (fun i => MvPolynomial.map O.subtype (mask i)) (u j)

/-- One copy of the constant, one of the point, and one per free vector. -/
def family (P : (I → L) →ₗ[L] MvPolynomial σ L) (y : I → L)
    (W : Submodule L (I → L)) : Option (Option (Fin (Module.finrank L W))) →
      MvPolynomial σ L
  | none => 1
  | some none => P y
  | some (some i) => P (Module.finBasis L W i).val

theorem family_mem (P : (I → L) →ₗ[L] MvPolynomial σ L) (y : I → L)
    (W : Submodule L (I → L)) {z : I → L} (hz : z ∈ W) :
    P z ∈ Submodule.span L (Set.range (family P y W)) := by
  classical
  let b := Module.finBasis L W
  let x : W := ⟨z,hz⟩
  have he := congrArg (P.comp W.subtype) (b.sum_repr x)
  rw [map_sum] at he
  change (P.comp W.subtype) x ∈ _
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (some (some i))))

variable [Fintype E]

theorem bound_of_representatives (π : O →+* F) (hsurj : Function.Surjective π)
    (mask : I → MvPolynomial σ O) (u : E → I → L) (s : L) (y : I → L)
    (W : Submodule L (I → L))
    (h : ∀ j, ∃ a : L, ∃ z ∈ W, ∃ δ : I → O,
      ∀ i, z i = u j i - a * y i + s * (δ i : L)) (B : ℕ) :
    Module.Finite F (space π s (generators mask u) B) ∧
      Module.finrank F (space π s (generators mask u) B) ≤
        (Module.finrank L W + 2)^B := by
  choose a z hz δ he using h
  let P := project (fun i => MvPolynomial.map O.subtype (mask i))
  let p := family P y W
  have h1 : 1 ∈ Submodule.span L (Set.range p) :=
    Submodule.subset_span (Set.mem_range_self none)
  have hg (j : E) : generators mask u j + C s *
      MvPolynomial.map O.subtype (project mask (δ j)) ∈
      Submodule.span L (Set.range p) := by
    rw [project_map,← smul_eq_C_mul]
    change P (u j) + s • P (fun i => (δ j i : L)) ∈ _
    have he' : u j + s • (fun i => (δ j i : L)) = z j + a j • y := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
      abel
    rw [← map_smul,← map_add,he',map_add,map_smul]
    apply Submodule.add_mem _ (family_mem P y W (hz j))
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (some none)))
  have hr := product_bound (B := B) hsurj p h1 (fun j => project mask (δ j)) hg
  simpa only [Fintype.card_option,Fintype.card_fin,Nat.add_assoc] using hr

/-- Dimension estimate (20) for arbitrary lists in the specified module.
In fact the scalar coefficient of the point can lie in the large field. -/
theorem dimension (G : Gauss I K O) (π : O →+* F)
    (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x) (hsurj : Function.Surjective π)
    {D M R : ℕ} (hn : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M)
    (hs : ∀ S : Set I, R < Nat.card S → ∃ p, G.Relation S p)
    (mask : I → MvPolynomial σ O) (u : E → I → L)
    (hu : ∀ j, ∃ a : L, (fun i => u j i - a * G.y i) ∈ G.chart.Lambda D M) (B : ℕ) :
    Module.Finite F (space π (G.ι G.s) (generators mask u) B) ∧
      Module.finrank F (space π (G.ι G.s) (generators mask u) B) ≤
        (2+(R+D).choose D)^B := by
  obtain ⟨W,hW,hrep⟩ := G.representatives π hπ hn hM hs
  have h (j : E) : ∃ a : L, ∃ z ∈ W, ∃ δ : I → O,
      ∀ i, z i = u j i - a * G.y i + G.ι G.s * (δ i : L) := by
    obtain ⟨a,ha⟩ := hu j
    exact ⟨a,hrep _ ha⟩
  have hr := bound_of_representatives π hsurj mask u (G.ι G.s) G.y W h B
  exact ⟨hr.1,hr.2.trans (Nat.pow_le_pow_left (by omega) _)⟩

end WeightedCube.NoiseFree

end

/-!
# Pullback of jets and translation of the residue space

Precomposing a bounded positive-order functional with a polynomial map
fixing the center preserves the order bound. For a linear change this
gives the corresponding transformation of the coordinate image. An
integral shift of the observation polynomials commutes with taking a
noise-independent residue.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet

open MvPolynomial Passage

variable {I J K L : Type*} [Field K] [Field L] {O : Subring L}
    [Fintype I] [Fintype J] {D M : ℕ}

/-- Compose a positive-order functional with a centered polynomial map. -/
def pull (u : I → MvPolynomial J L) (a : Index J D → L) (b : Index I D) : L :=
  ∑ d, a d * motionJet u d b

theorem functional_pull {u : I → MvPolynomial J L} (hu : ∀ i, Order 1 (u i))
    (a : Index J D → L) (p : MvPolynomial I L) :
    functional (pull u a) p = functional a (subst u p) := by
  unfold functional
  simp only [pull,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum,← motion_functional hu d p]
  rfl

omit [Fintype J] in
theorem functional_sum (a : Index I D → L) (S : Finset J)
    (p : J → MvPolynomial I L) :
    functional a (∑ j ∈ S, p j) = ∑ j ∈ S, functional a (p j) := by
  simp only [functional,coeff_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Matrix substitution in centered coordinates. -/
def linearInput (T : Matrix I J L) (i : I) : MvPolynomial J L :=
  ∑ j, C (T i j) * X j

omit [Fintype I] in
theorem linearInput_positive (T : Matrix I J L) (i : I) : Order 1 (linearInput T i) :=
  Order.sum _ _ fun j _ => (Order.var j).mul_left _

namespace Chart

end Chart

end WeightedCube.Jet

namespace WeightedCube.NoiseFree

open MvPolynomial

variable {σ E K L A B : Type*} [Field K] [Field L] {O : Subring L}
    [CommRing A] [CommRing B]

theorem map_shift (φ : A →+* B) (r : σ → A) (p : MvPolynomial σ A) :
    MvPolynomial.map φ (shift r p) = shift (φ ∘ r) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [shift,eval₂Hom_C,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [shift,eval₂Hom_X',map_add,map_X,map_C,Function.comp_apply]

theorem map_shift_outer (φ : A →+* B) (r : σ → A)
    (P : MvPolynomial E (MvPolynomial σ A)) :
    MvPolynomial.map (MvPolynomial.map φ) (MvPolynomial.map (shift r) P) =
      MvPolynomial.map (shift (φ ∘ r)) (MvPolynomial.map (MvPolynomial.map φ) P) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_map,coeff_map,coeff_map,coeff_map,map_shift]

theorem shift_evaluate (s : L) (r : σ → L) (g : E → MvPolynomial σ L)
    (f : MvPolynomial E L) :
    MvPolynomial.map (shift r) (evaluate s g f) = evaluate s (shift r ∘ g) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [evaluate,eval₂Hom_C,RingHom.comp_apply,map_C,shift]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp only [evaluate,eval₂Hom_X',map_add,map_mul,map_C,map_X,Function.comp_apply,
      shift,eval₂Hom_C]

variable {π : O →+* K} {s : L} {g : E → MvPolynomial σ L} {b : ℕ}
    {w : MvPolynomial σ K}

theorem Witness.shifted (r : σ → O) (hw : Witness π s g b w) :
    Witness π s (shift (O.subtype ∘ r) ∘ g) b (shift (π ∘ r) w) := by
  obtain ⟨f,hf,P,hP,hr⟩ := hw
  refine ⟨f,hf,MvPolynomial.map (shift r) P,?_,?_⟩
  · rw [map_shift_outer,hP,shift_evaluate]
  · rw [map_shift_outer,hr,map_C]

theorem space_shift (r : σ → O) (hw : w ∈ space π s g b) :
    shift (π ∘ r) w ∈ space π s (shift (O.subtype ∘ r) ∘ g) b := by
  induction hw using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span (Witness.shifted r hw)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add w z _ _ hw hz => rw [map_add]; exact Submodule.add_mem _ hw hz
  | smul c w _ hw =>
    rw [smul_eq_C_mul,map_mul,shift_C,← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hw

theorem shift_back (r : σ → O)
    (hw : w ∈ space π s (shift (O.subtype ∘ r) ∘ g) b) :
    shift (-(π ∘ r)) w ∈ space π s g b := by
  have h := space_shift (-r) hw
  have he : ∀ φ : O →+* K, φ ∘ (-r) = -(φ ∘ r) := fun φ => by
    funext i
    exact map_neg φ (r i)
  have he' : O.subtype ∘ (-r) = -(O.subtype ∘ r) := by
    funext i
    exact map_neg O.subtype (r i)
  have hg : shift (-(O.subtype ∘ r)) ∘ (shift (O.subtype ∘ r) ∘ g) = g := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,shift_add,neg_add_cancel,shift_zero]
  rw [he π,he',hg] at h
  exact h

end WeightedCube.NoiseFree

end

/-!
# Connecting the finite rank guard to the representative theorem

The ordinary columns encode monomials in the displayed variables. Each
noise column can encode an arbitrary integral polynomial in the two blocks
of variables, in particular one monomial involving fresh noise. A
combination with zero noise block gives a witness for (19). This gives a
direct second-cube theorem from scalar multiaffine relations and the finite
valuation guard.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor Lift Jet

variable {σ I J E N K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}
    {S : Finset (σ →₀ ℕ)} [Fintype N]

section Decode

variable {A A' : Type*} [CommRing A] [CommRing A']

/-- Decode the entire noisily evaluated row. -/
def unpack (η : N → MvPolynomial E (MvPolynomial σ A))
    (M : Matrix J (S ⊕ N) A) (j : J) : MvPolynomial E (MvPolynomial σ A) :=
  C (ordinary M j) + ∑ n, C (C (M j (.inr n))) * η n

def mapped (φ : A →+* A') (η : N → MvPolynomial E (MvPolynomial σ A)) :=
  fun n => MvPolynomial.map (MvPolynomial.map φ) (η n)

theorem map_unpack (φ : A →+* A') (η : N → MvPolynomial E (MvPolynomial σ A))
    (M : Matrix J (S ⊕ N) A) (j : J) :
    MvPolynomial.map (MvPolynomial.map φ) (unpack η M j) =
      unpack (mapped φ η) (M.map φ) j := by
  simp only [unpack,mapped,map_add,map_sum,map_C,map_ordinary,map_mul,Matrix.map_apply]

variable [Fintype J]

theorem unpack_mul (η : N → MvPolynomial E (MvPolynomial σ A))
    (P : Matrix J J A) (M : Matrix J (S ⊕ N) A) (j : J) :
    unpack η (P*M) j = ∑ k, C (C (P j k)) * unpack η M k := by
  simp only [unpack,ordinary_mul,smul_eq_C_mul,map_sum,map_mul,mul_add,
    Finset.sum_add_distrib,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,← mul_assoc]
  congr 1
  rw [Finset.sum_comm]

theorem unpack_code {R : J → Row σ K N} (hS : Covers S R)
    (η : N → MvPolynomial E (MvPolynomial σ K)) (c : J → K)
    (w : MvPolynomial σ K) (hw : ∑ j, c j • R j = (w,0)) :
    (∑ j, C (C (c j)) * unpack η (codeMatrix S R) j) = C w := by
  have ho : ∑ j, C (c j) * (R j).1 = w := by
    simpa only [Prod.fst_sum,Prod.smul_fst,smul_eq_C_mul] using congrArg Prod.fst hw
  have hn (n : N) : (∑ j, c j * (R j).2 n) = 0 := by
    simpa only [Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply] using congrFun (congrArg Prod.snd hw) n
  simp only [unpack,ordinary_code hS,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [← ho,map_sum]
  simp only [map_mul]
  suffices h : (∑ j, ∑ n, C (C (c j)) * (C (C ((R j).2 n)) * η n)) = 0 by
    exact add_eq_left.mpr h
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro n _
  simp only [← mul_assoc,← map_mul,← Finset.sum_mul,← map_sum,hn,map_zero,zero_mul]

end Decode

variable {s : L} {g : E → MvPolynomial σ L} {B : ℕ}

def Achievable (s : L) (g : E → MvPolynomial σ L) (B : ℕ)
    (p : MvPolynomial E (MvPolynomial σ L)) : Prop :=
  ∃ f : MvPolynomial E L, f.totalDegree ≤ B ∧ p = evaluate s g f

theorem linear_combination [Fintype J] {p : J → MvPolynomial E (MvPolynomial σ L)}
    (hp : ∀ j, Achievable s g B (p j)) (c : J → L) :
    Achievable s g B (∑ j, C (C (c j)) * p j) := by
  choose f hf he using hp
  refine ⟨∑ j, C (c j) * f j,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact hf j
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [he,map_mul,evaluate,eval₂Hom_C,RingHom.comp_apply]

variable [Fintype J] [DecidableEq J] {π : O →+* F}
    {M₀ : Matrix J (S ⊕ N) L} {R₀ : J → Row σ F N}

/-- A combination of normalized rows whose reduced noise block vanishes
is a degree-bounded witness for the abstract noise-independent space. -/
theorem matrix_witness (hsurj : Function.Surjective π)
    (hm : Represents O.subtype π M₀ R₀)
    (η : N → MvPolynomial E (MvPolynomial σ O))
    (hrow : ∀ j, Achievable s g B (unpack (mapped O.subtype η) M₀ j))
    (w : MvPolynomial σ F) (hw : w ∈ noiseFree R₀) : Witness π s g B w := by
  classical
  obtain ⟨hS,p,D,hn,he⟩ := hm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (show (w,0) ∈ Submodule.span F (Set.range R₀) from hw)
  choose a ha using fun j => hsurj (c j)
  let P := ∑ j, C (C (a j)) * unpack η D j
  have hr : MvPolynomial.map (MvPolynomial.map π) P = C w := by
    simp only [P,map_sum,map_mul,map_C,ha,map_unpack,he]
    exact unpack_code hS (mapped π η) c w hc
  have hD (j : J) : Achievable s g B
      (MvPolynomial.map (MvPolynomial.map O.subtype) (unpack η D j)) := by
    rw [map_unpack,hn.2,unpack_mul]
    exact linear_combination hrow _
  have hP : Achievable s g B (MvPolynomial.map (MvPolynomial.map O.subtype) P) := by
    simp only [P,map_sum,map_mul,map_C]
    exact linear_combination hD _
  obtain ⟨f,hf,hP⟩ := hP
  exact ⟨f,hf,P,hP,hr⟩

variable [Fintype I] [Fintype E]

theorem matrix_dimension (G : Gauss I K O) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x)
    (hsurj : Function.Surjective π) {D M R : ℕ}
    (hn : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M)
    (hs : ∀ S : Set I, R < Nat.card S → ∃ p, G.Relation S p)
    (mask : I → MvPolynomial σ O) (u : E → I → L)
    (hu : ∀ j, ∃ a : L, (fun i => u j i - a * G.y i) ∈ G.chart.Lambda D M)
    (hm : Represents O.subtype π M₀ R₀)
    (η : N → MvPolynomial E (MvPolynomial σ O))
    (hrow : ∀ j, Achievable (G.ι G.s) (generators mask u) B
      (unpack (mapped O.subtype η) M₀ j)) :
    Module.finrank F (noiseFree R₀) ≤ (2+(R+D).choose D)^B := by
  obtain ⟨hfin,hbound⟩ := dimension G π hπ hsurj hn hM hs mask u hu B
  haveI := hfin
  refine le_trans (Submodule.finrank_mono ?_) hbound
  exact fun w hw => Submodule.subset_span (matrix_witness hsurj hm η hrow w hw)

/-- Second cube with the representative theorem, the product estimate and
the rank guard combined. The two raw matrices are compared by their
maximal minor values. Covariance and decoding of the given rows are inputs. -/
theorem guarded_second_cube [Fintype σ]
    {Γ F' L' O' : Type*} [LinearOrder Γ] [Field F'] [Field L'] [CommRing O']
    [Algebra (Params σ F) F'] [IsFractionRing (Params σ F) F']
    {ν : L → Γ} {ι' : O' →+* L'} {π' : O' →+* F'} {ν' : L' → Γ}
    {M' : Matrix J (S ⊕ N) L'} {R' : J → Row σ F' N}
    (G : Gauss I K O) (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x) (hsurj : Function.Surjective π)
    {D M R : ℕ} (hn : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M)
    (hs : ∀ S : Set I, R < Nat.card S → ∃ p, G.Relation S p)
    (mask : I → MvPolynomial σ O) (u : E → I → L)
    (hu : ∀ j, ∃ a : L, (fun i => u j i - a * G.y i) ∈ G.chart.Lambda D M)
    (hν : Compares O.subtype ν) (hm : Represents O.subtype π M₀ R₀)
    (η : N → MvPolynomial E (MvPolynomial σ O))
    (hrow : ∀ j, Achievable (G.ι G.s) (generators mask u) B
      (unpack (mapped O.subtype η) M₀ j))
    (hinj' : Function.Injective ι') (hπ' : ∀ x, π' x ≠ 0 ↔ IsUnit x)
    (hν' : Compares ι' ν') (hm' : Represents ι' π' M' R')
    (hvals : ∀ q : J → S ⊕ N, ν (cols M₀ q).det = ν' (cols M' q).det)
    (hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ)
    (hcov : Covariant (noiseFree R₀) (noiseFree R')) :
    DetectsProper (noiseFree R₀) :=
  guarded_cube O.subtype_injective hπ hν hm hinj' hπ' hν' hm' hvals
    (lt_of_le_of_lt (matrix_dimension G hπ hsurj hn hM hs mask u hu hm η hrow)
      hsize) hcov

end WeightedCube.NoiseFree

end
