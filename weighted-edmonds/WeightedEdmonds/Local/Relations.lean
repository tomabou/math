import WeightedEdmonds.Local.LabelBound

/-!
# Refined universal multiaffine equations

Choose the primal or dual model separately on each set of positions.
The sum of the two degree budgets is bounded pointwise. The cheaper
presentation therefore meets the hypothesis of the complementary
squarefree count. Its identity holds in the primal model in either case.
-/

noncomputable section
namespace WSlope.Param.Refined
open Global MvPolynomial
variable {s d ℓ : Nat} {σ K : Type} [Field K]

theorem on_block (hc : Reduced s d) (t : Index (2^s) (Local s d)) :
    ∃ f : MvPolynomial (Fin (2^s)) K, (∀ i, degreeOf i f ≤ 1) ∧ f ≠ 0 ∧
      aeval (model s d K ∘ t) f = 0 := by
  let u := (s*d+2)*(2^s)
  let L := u/4
  have hp : 2 * (Fintype.card (Coord s d) + L).choose L < 2^Fintype.card (Fin (2^s)) := by
    rw [Fintype.card_fin]
    have ht : Fintype.card (Coord s d) = 1 + (s*d)*(s*d) := by
      simp [Coord, Slot, add_comm]
    rw [ht]
    exact hc
  let w := fun i => (model s d K (t i)).totalDegree
  let w' := fun i => (dualModel s d K (t i)).totalDegree
  have hsum : ∑ i, w i + ∑ i, w' i ≤ u := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => joint_degree (K := K) (t i)).trans ?_
    simp [u,Nat.mul_comm]
  by_cases hw : ∑ i, w i ≤ 2*L+1
  · exact light_relation (model s d K ∘ t) w L hw (fun _ => le_rfl) hp
  have hw' : ∑ i, w' i ≤ 2*L+1 := by unfold L at *; omega
  obtain ⟨p,h1,h2,h3⟩ := light_relation (dualModel s d K ∘ t) w' L hw' (fun _ => le_rfl) hp
  have h4 : aeval (dualModel s d K) (rename t p) = 0 := by
    rw [aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_rename]
    rw [aeval_eq_eval₂Hom] at h3
    exact h3
  have h5 := dual_relation _ h4
  rw [aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_rename] at h5
  exact ⟨p,h1,h2,(aeval_eq_eval₂Hom _ _).trans h5⟩

theorem equations (K : Type) [Field K] (hc : Reduced s d) :
    ∃ f : Index (2^s) (Local s d) → Test (Local s d) K,
      SparseFamily f (2^s) ∧ Vanishes (model s d K) f := by
  choose p hp hn hz using (fun t => on_block (K := K) hc t)
  refine ⟨fun t => rename t (p t),⟨?_,?_⟩,?_⟩
  · intro t he
    exact hn t (MvPolynomial.rename_injective t t.injective (he.trans (map_zero _).symm))
  · intro t
    refine ⟨t,?_,outside_degree t (p t)⟩
    intro i
    by_cases hi : i ∈ Set.range t
    · obtain ⟨j,rfl⟩ := hi
      rw [degreeOf_rename_of_injective t.injective]
      exact hp t j
    · rw [outside_degree t (p t) i hi]
      exact Nat.zero_le _
  · intro t
    simp only [MvPolynomial.eval₂Hom_rename]
    specialize hz t
    rw [MvPolynomial.aeval_eq_eval₂Hom] at hz
    exact hz

end WSlope.Param.Refined

end

/-!
# Homogeneous multiaffine equations for deterministic initialization

The generic scalar of the parameter model is an independent coordinate.
Replacing it by T times itself and comparing coefficients of T shows that
the model identity holds in each homogeneous component over any field.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {s d ℓ : Nat} {σ ι K R : Type} [Field K] [CommRing R]

theorem radial_component (φ : K →+* R) (g : σ → R) (f : Test σ K) (n : Nat) :
    ((eval₂Hom (Polynomial.C.comp φ) (fun i => Polynomial.C (g i) * Polynomial.X)) f).coeff n =
      eval₂Hom φ g (homogeneousComponent n f) := by
  classical
  rw [homogeneousComponent_apply]
  conv_lhs => arg 1; arg 2; rw [as_sum f]
  rw [map_sum, Polynomial.finset_sum_coeff, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂Hom_monomial,eval₂Hom_monomial,RingHom.comp_apply]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    ← map_pow, ← map_prod,← mul_assoc,← map_mul,Polynomial.coeff_C_mul_X_pow,
    Finsupp.degree_apply,eq_comm]

def radialParameter (K : Type) [Field K] (i : Coord s d) :
    Polynomial (MvPolynomial (Coord s d) K) :=
  match i with
  | none => Polynomial.C (X none) * Polynomial.X
  | some a => Polynomial.C (X (some a))

theorem radial_model (i : Local s d) :
    eval₂Hom (Polynomial.C.comp C) (radialParameter K) (model s d K i) =
      Polynomial.C (model s d K i) * Polynomial.X := by
  have he : smallMatrix (radialParameter K (s := s) (d := d)) =
      smallMatrix (Polynomial.C ∘ X) := by
    ext a b
    simp [smallMatrix,radialParameter]
  rw [model_at, model, ← coeff_map, map_reduced, reduced, reduced,he,
    coeff_C_mul,coeff_C_mul]
  change Polynomial.C (X none) * Polynomial.X * _ = Polynomial.C (X none) * _ * Polynomial.X
  rw [mul_right_comm]

theorem vanishes_component (f : Test (Local s d) K)
    (h : eval₂Hom C (model s d K) f = 0) (n : Nat) :
    eval₂Hom C (model s d K) (homogeneousComponent n f) = 0 := by
  let φ : K →+* Polynomial (MvPolynomial (Coord s d) K) := Polynomial.C.comp C
  let ρ := eval₂Hom φ (radialParameter K (s := s) (d := d))
  have he : ρ.comp C = φ := RingHom.ext fun i => eval₂Hom_C _ _ _
  have hs : ∀ i : Local s d, ρ (model s d K i) = Polynomial.C (model s d K i) * Polynomial.X :=
    radial_model
  replace h := congrArg ρ h
  rw [map_zero, map_eval₂Hom, he] at h
  simp only [hs] at h
  rw [← radial_component]
  exact (congrArg (fun p => Polynomial.coeff p n) h).trans (Polynomial.coeff_zero n)

def Graded (f : ι → Test σ K) : Prop := ∀ a, ∃ n, (f a).IsHomogeneous n

theorem graded_family [Fintype σ] (f : ι → Test σ K) (hf : SparseFamily f ℓ) :
    ∃ n : ι → Nat, SparseFamily (fun i => homogeneousComponent (n i) (f i)) ℓ ∧
      (∀ i, n i ≤ (f i).totalDegree) := by
  classical
  choose a ha using fun i => support_nonempty.mpr (hf.nonzero i)
  let n := fun i => (a i).degree
  let g := fun i => homogeneousComponent (n i) (f i)
  have hn (i) : g i ≠ 0 := by
    have hh : coeff (a i) (g i) ≠ 0 := by
      simpa [g,n,coeff_homogeneousComponent] using (mem_support_iff.mp (ha i))
    intro he
    exact hh (by rw [he,coeff_zero])
  have hd (i : ι) (j : σ) : degreeOf j (g i) ≤ degreeOf j (f i) := by
    apply degreeOf_le_iff.mpr
    intro m hm
    apply degreeOf_le_iff.mp (le_refl (degreeOf j (f i))) m
    rw [mem_support_iff]
    unfold g at hm
    rw [mem_support_iff,coeff_homogeneousComponent] at hm
    split at hm
    · exact hm
    · contradiction
  refine ⟨n,⟨hn,?_⟩,fun i => le_of_not_gt fun h => hn i (homogeneousComponent_eq_zero _ _ h)⟩
  intro t
  obtain ⟨i,hi,hz⟩ := hf.sparse t
  exact ⟨i,fun j => (hd i j).trans (hi j),
    fun j hj => Nat.eq_zero_of_le_zero ((hd i j).trans_eq (hz j hj))⟩

theorem graded_relations {f : Index ℓ (Local s d) → Test (Local s d) K}
    (hf : SparseFamily f ℓ) (hv : Vanishes (model s d K) f) :
    ∃ g : Index ℓ (Local s d) → Test (Local s d) K,
      SparseFamily g ℓ ∧ Vanishes (model s d K) g ∧ LowDegree g ℓ ∧ Graded g := by
  obtain ⟨n,hs,_⟩ := graded_family f hf
  choose i hi hz using hs.sparse
  refine ⟨fun t => homogeneousComponent (n (i t)) (f (i t)),
    ⟨fun t => hs.nonzero _,fun t => ⟨t,hi t,hz t⟩⟩,fun t => vanishes_component _ (hv _) _,
    fun t => selected_degree _ t (hi t) (hz t),fun t => ⟨_, homogeneousComponent_isHomogeneous _ _⟩⟩

end WSlope.Param

end

/-!
# Scaling the coefficients of a translated equation

A homogeneous equation stays equivariant under simultaneous rescaling
of the table coordinates after extracting any coefficient of its
symbolic internal translation. The argument works over every coefficient
ring and uses polynomial substitution throughout.
-/

noncomputable section

namespace WSlope.Param

open Global Raw MvPolynomial

variable {s d n : Nat} {σ μ ι K : Type} [Field K]

def Equivariant (p : Test σ K) (n : Nat) : Prop :=
  ∀ {R : Type} [CommRing R] (φ : K →+* R) (c : R) (v : σ → R),
    eval₂Hom φ (fun i => c * v i) p = c^n * eval₂Hom φ v p

theorem equivariant (p : Test σ K) (h : p.IsHomogeneous n) : Equivariant p n := by
  intro R _ φ c v
  rw [as_sum p,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : ∑ i ∈ m.support, m i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.mp hm)
  rw [eval₂Hom_monomial,eval₂Hom_monomial]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
  exact mul_left_comm _ _ _

variable [Fintype σ]
theorem symbolic_at {R : Type} [CommRing R] (pos : σ ↪ (μ →₀ Nat))
    (f : Test σ K) (φ : K →+* R) (v : σ → R) :
    MvPolynomial.map (eval₂Hom φ v) (symbolic pos f) =
      eval₂Hom (C.comp φ) (translateVec pos X (C ∘ v)) f := by
  let ψ := MvPolynomial.map (σ := μ) (eval₂Hom φ v)
  have he : ψ.comp embedded = C.comp φ := by
    apply RingHom.ext
    intro a
    simp [ψ,embedded,eval₂Hom_C]
  have hx : ψ ∘ X = X := by funext i; simp [ψ]
  have hv : ψ ∘ (C ∘ X) = C ∘ v := by funext i; simp [ψ]
  rw [symbolic,MvPolynomial.map_eval₂Hom]
  apply eval₂Hom_congr he _ rfl
  exact (map_translateVec ψ pos X (C ∘ X)).trans (by rw [hx,hv])

theorem Equivariant.coefficient (pos : σ ↪ (μ →₀ Nat)) {f : Test σ K}
    (h : Equivariant f n) (m : μ →₀ Nat) :
    Equivariant (coeff m (symbolic pos f)) n := by
  intro R _ φ c v
  rw [← coeff_map,← coeff_map,symbolic_at,symbolic_at]
  have he : C ∘ (fun i => c * v i) =
      fun i => (C c : MvPolynomial μ R) * (C (v i)) :=
    funext fun _ => map_mul _ _ _
  rw [he,translateVec_scale,h,← map_pow,coeff_C_mul]
  rfl

theorem equivariant_box [Fintype ι] (f : ι → Test (Local s d) K)
    (h : Graded f) : ∀ a, ∃ n, Equivariant (boxTests f a) n := by
  intro a
  obtain ⟨n,hn⟩ := h a.1
  exact ⟨n,Equivariant.coefficient (box (Fin s) d) (equivariant _ hn) (coverPos _ f a.2)⟩

end WSlope.Param

end

/-!
# Smaller tables over every field

In rank two it suffices to store coefficients on at most twelve labels.
In rank one nine suffice. Every field and every determinant size use the
same arithmetic grid formula as before with these improved label counts.
The equations can be chosen homogeneous.
-/

noncomputable section
namespace WSlope.Param.Refined

open Global WScaling WScaling.Polynomial WScaling.Interface
open scoped NNRat Classical

variable {m N s d : Nat} {K : Type} [Field K]

def labels (d : Nat) := if d ≤ 1 then 9 else if d = 2 then 12 else sizeForRank d

abbrev Tests (d : Nat) (K : Type) [Field K] := Equations (labels d) (2^labels d) d K

def Family (K : Type) [Field K] (s d : Nat) : Prop :=
  ∃ f : Index (2^s) (Local s d) → Test (Local s d) K,
    SparseFamily f (2^s) ∧ Vanishes (model s d K) f

theorem homogeneous_family (K : Type) [Field K] (d : Nat) :
    ∃ f : Tests d K, SparseFamily f (2^labels d) ∧
      Vanishes (model (labels d) (max 1 d) K) f ∧ LowDegree f (2^labels d) ∧ Graded f := by
  suffices ∃ f : Tests d K, SparseFamily f (2^labels d) ∧
      Vanishes (model (labels d) (max 1 d) K) f by
    obtain ⟨f,hs,hv⟩ := this
    exact graded_relations hs hv
  change Family K (labels d) (max 1 d)
  unfold labels
  by_cases h : d ≤ 1
  · simp only [if_pos h,max_eq_left h]
    exact equations K rank_one_count
  by_cases g : d = 2
  · subst d; exact equations K rank_two_count
  simp only [if_neg h,if_neg g]
  exact universal K (rank_arity d)

end WSlope.Param.Refined

end

/-!
# Dilation of the noisy slice

Multiplying the whole stored slice by c and substituting cU for the
noise multiplies a homogeneous test of degree n by cⁿ. The same equality
holds after extracting any order, including a prescribed common order
shared by a group of rows.
-/

noncomputable section

namespace WSlope.Param

open MvPolynomial

variable {P n : Nat} {σ K ι : Type} [Field K]

def dilate (c : K) : Test σ K →+* Test σ K :=
  eval₂Hom C fun i => C c * X i

@[simp] theorem dilate_C (c a : K) : dilate c (C a : Test σ K) = C a :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem dilate_X (c : K) (i : σ) : dilate c (X i) = C c * X i :=
  MvPolynomial.eval₂Hom_X' _ _ _

def dilateSlice (c : K) (B : Slice P σ K) : Slice P σ K := fun b i => c * B b i

theorem dilate_inverse {c : K} (hc : c ≠ 0) (B : Slice P σ K) :
    dilateSlice c⁻¹ (dilateSlice c B) = B := by
  funext b i
  simp [dilateSlice,inv_mul_cancel_left₀ hc]

theorem dilate_input (c : K) (B : Slice P σ K) (i : σ) :
    (centerInput (dilateSlice c B) i).map (dilate c) =
      Polynomial.C (C c) * centerInput B i := by
  simp only [centerInput,dilateSlice, Polynomial.map_add, Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,dilate_X,dilate_C,map_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · exact mul_left_comm _ _ _

theorem dilate_center (c : K) (B : Slice P σ K) (p : Test σ K) (h : Equivariant p n) :
    (atCenter (dilateSlice c B) p).map (dilate c) =
      Polynomial.C (C (c^n)) * atCenter B p := by
  let φ := Polynomial.mapRingHom (dilate c (σ := σ))
  let ψ : K →+* Curve σ K := Polynomial.C.comp C
  have he : φ.comp ψ = ψ := by
    apply RingHom.ext
    intro a
    change (Polynomial.C (C a)).map (dilate c) = Polynomial.C (C a)
    rw [Polynomial.map_C,dilate_C]
  change φ (eval₂Hom ψ _ p) = _
  rw [MvPolynomial.map_eval₂Hom,he]
  have ht : ∀ i, φ (centerInput (dilateSlice c B) i) =
      Polynomial.C (C c) * centerInput B i := dilate_input c B
  simp only [ht]
  rw [h,← map_pow,← map_pow]
  rfl

theorem dilate_reduced (c : K) (B : Slice P σ K) (p : ι → Test σ K) (ord : ι → Nat)
    (j : ι) (h : Equivariant (p j) n) :
    dilate c (knownReduced (dilateSlice c B) p ord j) = C (c^n) * knownReduced B p ord j := by
  unfold knownReduced
  rw [← Polynomial.coeff_map,dilate_center c B _ h,Polynomial.coeff_C_mul]

theorem dilate_tangent (c : K) (p : Test σ K) (v : σ → K) :
    tangent (dilate c p) v = dilate c (tangent p (fun i => c * v i)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,tangent_add,tangent_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,tangent_mul,hp,tangent_mul,map_add,map_mul,map_mul,tangent_X,
      dilate_C,dilate_X,tangent_mul,tangent_C,tangent_X,map_mul,zero_mul,add_zero]

end WSlope.Param

end

/-!
# The scalar factor of an ordinary inverse chart

The numerical certificate consists of common order attainment and
injectivity on missing directions. This portion of certification depends
only on the stored slice and is invariant under nonzero scaling. Universal
lower bounds are kept separately on the full family.
-/

noncomputable section
namespace WSlope.Param

open Global MvPolynomial

variable {P s d : Nat} {σ μ K ι : Type} [Field K]

structure Regular (sys : System s d ι K) (ord : ι → Nat) (B : Slice P (Local s d) K) :
    Prop where
  attained : ∀ a, ∃ b ∈ sys.peers a, knownReduced B sys.tests ord b ≠ 0
  good : Good (Known s d) (knownReduced B sys.tests ord)

theorem Regular.scale {sys : System s d ι K} {ord : ι → Nat}
    {B : Slice P (Local s d) K} (h : Regular sys ord B)
    (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n) {c : K} (hc : c ≠ 0) :
    Regular sys ord (dilateSlice c B) := by
  constructor
  · intro a
    obtain ⟨b,hb,hn⟩ := h.attained a
    obtain ⟨n,hf⟩ := ht b
    refine ⟨b,hb,?_⟩
    intro hz
    have he := dilate_reduced c B sys.tests ord b hf
    rw [hz,map_zero] at he
    exact (mul_ne_zero (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hc)) hn) he.symm
  · intro v hv hz
    let u := fun i => c⁻¹ * v i
    have hu : Supported (Known s d) u := by
      intro i hi
      simp [u,hv i hi]
    have he : (fun i => c * u i) = v := by
      funext i
      simp [u,mul_inv_cancel_left₀ hc]
    have ht' (i : ι) : tangent (knownReduced B sys.tests ord i) u = 0 := by
      obtain ⟨n,hf⟩ := ht i
      have hh := dilate_tangent c (knownReduced (dilateSlice c B) sys.tests ord i) u
      rw [dilate_reduced _ _ _ _ i hf, tangent_mul, tangent_C, zero_mul,add_zero,
        he,hz,map_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hc))
    intro i
    rw [← he]
    simp [h.good u hu ht' i]

theorem regular_iff {sys : System s d ι K} {ord : ι → Nat}
    {B : Slice P (Local s d) K}
    (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n) {c : K} (hc : c ≠ 0) :
    Regular sys ord (dilateSlice c B) ↔ Regular sys ord B := by
  apply Iff.intro _ (fun h => h.scale ht hc)
  intro h
  have hh := h.scale ht (inv_ne_zero hc)
  rw [dilate_inverse hc] at hh
  exact hh

variable [Fintype μ] [DecidableEq μ]

theorem regular_of_certified {sys : System s d ι K} {ord : ι → Nat}
    {A : Full P d μ K} {e : Block s μ} (h : CertifiedAt sys A e ord) :
    Regular sys ord (centerPart e (observe s A)) :=
  ⟨h.attained,h.good⟩

theorem certified_of_regular {sys : System s d ι K} {ord : ι → Nat}
    {A : Full P d μ K} {e : Block s μ} {c : μ → K}
    (h : CertifiedAt sys (moved A c) e ord) (y : μ → K)
    (hr : Regular sys ord (centerPart e (observe s (moved A y)))) :
    CertifiedAt sys (moved A y) e ord := by
  have hl := h.lower.moved (-c)
  rw [moved_compose,neg_add_cancel,moved_zero] at hl
  exact ⟨hl.moved y,h.common,hr.attained,hr.good⟩

end WSlope.Param

end

/-!
# Numerical guards retaining their chosen witness

The rank minor and one nonzero coefficient per attainment group are
multiplied into a single polynomial. It stays nonzero at the supplied
parameter value. This stronger property allows further restriction to
a linear parameter image.
-/

noncomputable section

namespace WSlope.Param
open Global MvPolynomial
variable {μ σ ι K : Type} [Field K] {a b : Nat} {x : μ → K}

def GuardAt (x : μ → K) (p : (μ → K) → Prop) (a : Nat) : Prop :=
  ∃ f : MvPolynomial μ K, eval x f ≠ 0 ∧ f.totalDegree ≤ a ∧ ∀ θ, eval θ f ≠ 0 → p θ

theorem GuardAt.mono {p q : (μ → K) → Prop} (h : GuardAt x p a)
    (hp : ∀ θ, p θ → q θ) : GuardAt x q a := by
  obtain ⟨f,hf,hd,he⟩ := h
  exact ⟨f,hf,hd,fun θ hθ => hp θ (he θ hθ)⟩

theorem GuardAt.and {p q : (μ → K) → Prop} (h : GuardAt x p a)
    (h' : GuardAt x q b) : GuardAt x (fun θ => p θ ∧ q θ) (a+b) := by
  obtain ⟨f,hf,hd,he⟩ := h
  obtain ⟨g,hg,hd',he'⟩ := h'
  refine ⟨f*g,by rw [map_mul]; exact mul_ne_zero hf hg,
    (totalDegree_mul _ _).trans (Nat.add_le_add hd hd'),?_⟩
  intro θ hθ
  rw [map_mul] at hθ
  exact ⟨he θ (left_ne_zero_of_mul hθ),he' θ (right_ne_zero_of_mul hθ)⟩

theorem guard_all [Fintype ι] {p : ι → (μ → K) → Prop}
    (h : ∀ i, GuardAt x (p i) a) :
    GuardAt x (fun θ => ∀ i, p i θ) (Fintype.card ι * a) := by
  classical
  unfold GuardAt at h
  choose f hf hd hp using h
  refine ⟨∏ i, f i, ?_, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  · apply (totalDegree_finset_prod _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => (f i).totalDegree)
      (g := fun _ => a) (fun i _ => hd i)
  · intro θ hr i
    rw [map_prod] at hr
    exact hp i θ (Finset.prod_ne_zero_iff.mp hr i (Finset.mem_univ i))

theorem guard_nonzero (p : Nested μ σ K) (h : Bounded p a)
    (hr : MvPolynomial.map (eval x) p ≠ 0) :
    GuardAt x (fun θ => MvPolynomial.map (eval θ) p ≠ 0) a := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hr
  have hn := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_map] at hn
  refine ⟨coeff m p,hn,h m,?_⟩
  intro θ hθ hz
  apply hθ
  rw [← MvPolynomial.coeff_map,hz,coeff_zero]

theorem guard_good [Fintype σ] [DecidableEq σ] (known : σ → Prop) [DecidablePred known]
    (g : ι → Nested μ σ K) (h : ∀ i, Bounded (g i) a)
    (hg : Good known (mapTests (eval x) g)) :
    GuardAt x (fun θ => Good known (mapTests (eval θ) g))
      (Fintype.card (Missing known) * a) := by
  obtain ⟨row,expo,hu⟩ := exists_minor known (mapTests (eval x) g) hg
  have hn := hu.ne_zero
  rw [← map_systemMatrix, ← RingHom.map_det] at hn
  refine ⟨(systemMatrix known row expo g).det,hn,?_,?_⟩
  · apply det_degree
    intro i j
    change (coeff (expo i) (tangent (g (row i)) (unitVec _ j.val))).totalDegree ≤ a
    rw [tangent_unit]
    exact (h _).diff _ _
  · intro θ hθ
    rw [RingHom.map_det, map_systemMatrix] at hθ
    exact matrix_good known row expo _ (isUnit_iff_ne_zero.mpr hθ)

variable {P s d : Nat} [Fintype ι]

def guardCost (a : Nat) (sys : System s d ι K) :=
  let D := testDegree sys.tests * a
  Fintype.card (Missing (Known s d)) * D + Fintype.card ι * D

theorem regular_guard (B : Slice P (Local s d) (MvPolynomial μ K))
    (hb : ∀ k i, (B k i).totalDegree ≤ a)
    (sys : System s d ι K) (ord : ι → Nat)
    (h : Regular sys ord (mapSlice (eval x) B)) :
    GuardAt x (fun θ => Regular sys ord (mapSlice (eval θ) B)) (guardCost a sys) := by
  let g := knownReduced B (mapTests C sys.tests) ord
  let D := testDegree sys.tests * a
  have hd : ∀ i, Bounded (g i) D := fun i =>
    test_degree B hb (sys.tests i) (testDegree_bound sys.tests i) (ord i)
  have he (θ : μ → K) : mapTests (eval θ) g =
      knownReduced (mapSlice (eval θ) B) sys.tests ord := by
    have hc : (eval θ).comp C = RingHom.id K := RingHom.ext fun _ => eval_C _
    have ht : mapTests (RingHom.id K) sys.tests = sys.tests := by
      funext i
      apply MvPolynomial.ext
      intro m
      simp only [mapTests, MvPolynomial.coeff_map, RingHom.id_apply]
    unfold g
    rw [map_knownReduced,map_tests_comp,hc,ht]
  have hg := h.good
  rw [← he] at hg
  have h1 := guard_good (Known s d) g hd hg
  have h2 : ∀ i, GuardAt x (fun θ => ∃ j ∈ sys.peers i, mapTests (eval θ) g j ≠ 0) D := by
    intro i
    obtain ⟨j,hj,hn⟩ := h.attained i
    rw [← he] at hn
    exact (guard_nonzero (g j) (hd j) (x := x) hn).mono (fun _ hz => ⟨j,hj,hz⟩)
  apply (h1.and (guard_all h2)).mono
  intro θ hθ
  rw [he] at hθ
  exact ⟨hθ.2,hθ.1⟩

end WSlope.Param

end

/-!
# The compact polynomial for an inverse chart

There are (sd)² response coordinates, independently of the size of the
original pencil. At zero weight only the zeroth precision slice is
present. Its entries have total degree at most 1+sd in the response.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling.Polynomial

variable {P s d : Nat} {K ι : Type} [Field K]

abbrev Address (s d : Nat) := Fin ((s*d)*(s*d))

def atom (s d : Nat) (K : Type) [Field K] :
    Coord s d → MvPolynomial (Address s d) K
  | none => 1
  | some (i,j) => X (finProdFinEquiv (finProdFinEquiv i,finProdFinEquiv j))

def chartParam (P s d : Nat) (K : Type) [Field K] :
    Slice P (Local s d) (MvPolynomial (Address s d) K) :=
  fun k i => if k.val = 0 then eval₂Hom C (atom s d K) (model s d K i) else 0

theorem param_degree (k : Fin P) (i : Local s d) :
    (chartParam P s d K k i).totalDegree ≤ 1+s*d := by
  rw [chartParam]
  split
  · have ha : ∀ j, (atom s d K j).totalDegree ≤ 1 := by
      rintro (_ | ⟨a,b⟩) <;> simp [atom]
    have hh := Weighted.Count.degree_subst (atom s d K) ha (model s d K i) (model_degree i)
    rw [one_mul,aeval_eq_eval₂Hom] at hh
    exact hh
  · simp

def rawBlock (B : Rect (s*d) (s*d) K) : Matrix (Slot s d) (Slot s d) K :=
  Matrix.of fun i j => B (finProdFinEquiv i) (finProdFinEquiv j)

theorem atom_at (B : Rect (s*d) (s*d) K) :
    eval (WScaling.Polynomial.pack B) ∘ atom s d K = assigned 1 (rawBlock B) := by
  funext i
  rcases i with (_ | ⟨i,j⟩)
  · simp [atom,assigned]
  · simp [atom,assigned,rawBlock,WScaling.Polynomial.pack]

def evaluateParam (P s d : Nat) (x : Address s d → K) :=
  mapSlice (eval x) (chartParam P s d K)

theorem param_at (B : Rect (s*d) (s*d) K) (k : Fin P) (i : Local s d) :
    evaluateParam P s d (WScaling.Polynomial.pack B) k i =
      if k.val = 0 then coeff (box (Fin s) d i)
        (WSlope.Param.reduced (assigned 1 (rawBlock B))) else 0 := by
  have he : (eval (WScaling.Polynomial.pack B)).comp C = RingHom.id K :=
    RingHom.ext fun _ => eval_C _
  unfold evaluateParam mapSlice chartParam
  split
  · rw [MvPolynomial.map_eval₂Hom,he]
    refine (MvPolynomial.eval₂Hom_congr rfl (atom_at B) rfl).trans ?_
    exact model_at _ _ _
  · rw [map_zero]

theorem compact_guard [Fintype ι] (sys : System s d ι K) (ord : ι → Nat)
    (x : Address s d → K) (hr : Regular sys ord (evaluateParam P s d x)) :
    GuardAt x (fun z => Regular sys ord (evaluateParam P s d z)) (guardCost (1+s*d) sys) :=
  regular_guard _ (fun _ _ => param_degree _ _) _ _ hr

end WSlope.Param

end

/-!
# The initial slice as a polynomial in the inverse response

All slots of a local block are relabeled by Fin (sd). For an invertible
numerical pencil the initial slice is the compact response polynomial
times its determinant. The underlying factorization depends on the
block and the input matrices only.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling WScaling.Polynomial WScaling.Interface

variable {P s d N m : Nat} {K : Type} [Field K]

def packLeft (V : Matrix (Slot s d) (Fin N) K) : Rect (s*d) N K :=
  Matrix.of fun i j => V (finProdFinEquiv.symm i) j

def packRight (U : Matrix (Fin N) (Slot s d) K) : Rect N (s*d) K :=
  Matrix.of fun i j => U i (finProdFinEquiv.symm j)

theorem rawBlock_mul (V : Matrix (Slot s d) (Fin N) K)
    (R : Square N K) (U : Matrix (Fin N) (Slot s d) K) :
    rawBlock (packLeft V * R * packRight U) = V * R * U := by
  apply Matrix.ext
  intro i j
  simp only [rawBlock,Matrix.mul_apply,packLeft,packRight,Matrix.of_apply,Equiv.symm_apply_apply]

structure Blocks (A : Fin m → Square N K) (s d : Nat) where
  U : Block s (Fin m) → Matrix (Fin N) (Slot s d) K
  V : Block s (Fin m) → Matrix (Slot s d) (Fin N) K
  identity : ∀ (e : Block s (Fin m)) M, pencil M (A ∘ e) =
    M.map C + (U e).map C * localDiagonal s d K * (V e).map C

theorem blocks_of_rank (A : Fin m → Square N K) (h : ∀ i, (A i).rank ≤ d) (s : Nat) :
    Nonempty (Blocks A s d) := by
  choose U V hi using fun e : Block s (Fin m) => pencil_blocks (A ∘ e) (d := d) (fun i => h _)
  exact ⟨⟨U,V,hi⟩⟩

def Blocks.params {A : Fin m → Square N K} (L : Blocks A s d)
    (e : Block s (Fin m)) (R : Square N K) : Address s d → K :=
  WScaling.Polynomial.pack (packLeft (L.V e) * R * packRight (L.U e))

theorem current_zero (F : Poly m K) (k : Fin P) :
    current F (fun _ => 0) 0 P k = if k.val = 0 then F else 0 := by
  apply MvPolynomial.ext
  intro a
  rw [current,window, normalized_coeff,dot_zero]
  by_cases h : k.val = 0
  · simp [h]
  · simp [h, show (0:ℤ) ≠ k.val by omega]

def startTable (P d : Nat) (M : Square N K) (A : Fin m → Square N K) (c : Fin m → K) :=
  coefficients d c (current (pencil M A).det (fun _ => 0) 0 P)

def inversePoint (M : Square N K) (A : Fin m → Square N K) (c : Fin m → K) :=
  (WScaling.Polynomial.affine M A c)⁻¹

theorem Blocks.compressed {A : Fin m → Square N K} (L : Blocks A s d)
    (e : Block s (Fin m)) (M : Square N K) (hm : M.det ≠ 0) :
    (pencil M (A ∘ e)).det =
      C M.det * WSlope.Param.reduced (assigned 1 (L.V e * M⁻¹ * L.U e)) := by
  letI := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hm)
  have he := WSlope.Param.compressed M 1 (L.U e) (L.V e)
  rw [map_one,one_mul,one_mul,Matrix.invOf_eq_nonsing_inv] at he
  rw [L.identity,he,reduced_assigned,reduced_assigned,map_one,one_mul]

theorem Blocks.slice {A : Fin m → Square N K} (L : Blocks A s d) (P : Nat)
    (e : Block s (Fin m)) (M : Square N K) (c : Fin m → K)
    (hc : (WScaling.Polynomial.affine M A c).det ≠ 0) :
    centerPart e (observe s (startTable P d M A c)) =
      dilateSlice (WScaling.Polynomial.affine M A c).det
        (evaluateParam P s d (L.params e (inversePoint M A c))) := by
  funext k i
  change coeff (box (Fin m) d (insertLocal e i)) (WeightedCube.shift c
    (current (pencil M A).det (fun _ => 0) 0 P k)) = _
  rw [current_zero, dilateSlice,Blocks.params,param_at,rawBlock_mul]
  split
  · rw [← atBlock_coeff,RingHom.map_det,atBlock_pencil,L.compressed e _ hc, coeff_C_mul]
    rfl
  · rw [map_zero,coeff_zero,mul_zero]

end WSlope.Param

end

/-!
# Local numerical guards for every inverse block

Each block has its own polynomial in (sd)² parameters. Its degree bound
depends on the local equations. Vanishing below the specified orders
is a global condition and is already available at the reference chart.
Only the compact numerical regularity condition must be checked.
-/

noncomputable section
namespace WSlope.Param

open Global MvPolynomial WScaling WScaling.Polynomial WScaling.Interface
variable {P s d N m : Nat} {K ι : Type} [Field K]
variable {M : Square N K} {A : Fin m → Square N K}
variable {c y : Fin m → K} {e : Block s (Fin m)} {ord : ι → Nat}
variable {sys : System s d ι K}

theorem moved_start (M : Square N K) (A : Fin m → Square N K)
    (ha : ∀ i, (A i).rank ≤ d) (P : Nat) (x : Fin m → K) :
    moved (startTable P d M A 0) x = startTable P d M A x := by
  unfold startTable
  rw [moved_coefficients _ _ _ (current_degree (pencil_degree M A ha) _ _ _),add_zero]

theorem Blocks.regular (L : Blocks A s d) (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (hc : (WScaling.Polynomial.affine M A c).det ≠ 0)
    (h : CertifiedAt sys (startTable P d M A c) e ord) :
    Regular sys ord (evaluateParam P s d (L.params e (inversePoint M A c))) := by
  have hr := regular_of_certified h
  rw [L.slice P e M c hc] at hr
  exact (regular_iff ht hc).mp hr

theorem Blocks.certified (L : Blocks A s d)
    (ha : ∀ i, (A i).rank ≤ d) (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (h : CertifiedAt sys (startTable P d M A c) e ord)
    (hy : (WScaling.Polynomial.affine M A y).det ≠ 0)
    (hr : Regular sys ord (evaluateParam P s d (L.params e (inversePoint M A y)))) :
    CertifiedAt sys (startTable P d M A y) e ord := by
  rw [← moved_start _ _ ha] at h ⊢
  apply certified_of_regular h
  rw [moved_start _ _ ha,L.slice P e M y hy]
  exact hr.scale ht hy

end WSlope.Param

end

/-!
# Existence of an initial inverse satisfying the sparse chart certificate

A reference point supplied by the chart theorem yields numerical guards
on the small inverse responses. The augmented pencil realizes an inverse
satisfying these guards simultaneously, while every old coordinate is
zero. The case with too few labels for any external displacement uses
the entire coefficient box and needs no such search.
-/

noncomputable section
namespace WSlope.Param

open Global MvPolynomial WScaling WScaling.Polynomial WScaling.Interface

variable {s d ℓ N m P : Nat} {K ι : Type} [Field K]

theorem start_budget (M : Square N K) (A : Fin m → Square N K)
    (ha : ∀ i, (A i).rank ≤ d) (hn : (pencil M A).det ≠ 0)
    {f : Index ℓ (Local s d) → Test (Local s d) K}
    (hf : Vanishes (model s d K) f) (hs : SparseFamily f ℓ)
    (hℓ : ℓ ≤ 2^s) (hsize : s < m) (P : Nat) :
    Budget (fun c => (WScaling.Polynomial.affine M A c).det ≠ 0 ∧
      Certified (canonical P f) (startTable P d M A c))
      (N + chartCost m (Raw.boxTests f)) := by
  have hb : Budget (fun c => (WScaling.Polynomial.affine M A c).det ≠ 0) N :=
    ⟨(pencil M A).det,hn,pencil_total M A,fun c h => by rwa [eval_pencil_det] at h⟩
  have hv := initial_valid (P := 1) (by decide) (mt (terms_nil _).mp hn)
  have hc := current_budget M A ha hv hf hs hℓ P
  exact (hb.and hc).mono (fun _ h => ⟨h.1,h.2 (by simpa using hsize)⟩)

end WSlope.Param

end
