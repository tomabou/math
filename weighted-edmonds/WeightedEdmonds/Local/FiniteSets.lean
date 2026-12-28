import WeightedEdmonds.Local.Reduction

/-!
# The zero displacement on every carrier gives the same response

The specialization from the full chart leaves every independent noise
variable fixed. Reducing at the common numerical point therefore gives
the same local polynomial on any carrier.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss

variable {s d : Nat} {Ω K k Γ I : Type} [DecidableEq Ω] [Field K] [Field k]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ} {A : Finset Ω}

theorem zero_keep (r : Data u k) (J : Finset Ω) (p : MvPolynomial (Ω ⊕ I) k) :
    slice (RingHom.id k) (0 : Ω → k)
      (r.specialize (keep I (limit u J)) p) =
      slice (RingHom.id k) (0 : Ω → k) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Data.specialize]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul]
    cases i with
    | inl i => by_cases hi : i ∈ J <;> simp [Data.specialize,keep,limit,hi]
    | inr i => simp [Data.specialize,keep]

omit [DecidableEq Ω] in
theorem residue_at (r : Data u k) (η θ : I → MvPolynomial Ω K)
    (δ : Ω → MvPolynomial Ω u.integer) (h : sub δ ∘ η = θ)
    (p : (r.test η).integer) (q : (r.test θ).integer) (he : p.val = q.val) :
    r.specialize δ (r.residue η p) = r.residue θ q := by
  subst θ
  exact r.residue_sub η δ p q he

variable [Fintype Ω]

theorem restricted_noise (u : Valuation K Γ) (e : Block s A) (J : Finset Ω)
    (b : Ω → K) (p : MvPolynomial Ω K) (a : K) :
    sub (keep (Local s d) (limit u J)) ∘ noisy (blockPoint e Finset.univ d b p) a =
      noisy (blockPoint e J d b p) a := by
  rw [noisy_sub]
  have ht : sub (limit u J) ∘ blockPoint e Finset.univ d b p = blockPoint e J d b p := by
    funext j
    exact congrFun (nested_samples u A J d b p) (.inl (insertLocal e j))
  rw [ht]

theorem common_response (r : Data u k) (e : Block s A) (J : Finset Ω)
    (b : Ω → K) (p : MvPolynomial Ω K) (a : K)
    (q : (r.test (noisy (blockPoint e Finset.univ d b p) a)).integer)
    (q' : (r.test (noisy (blockPoint e J d b p) a)).integer) (he : q.val = q'.val) :
    slice (RingHom.id k) (0 : Ω → k) (r.residue _ q') =
      slice (RingHom.id k) (0 : Ω → k) (r.residue _ q) := by
  rw [← residue_at r _ _ _ (restricted_noise u e J b p a) q q' he,zero_keep]

end WSlope.High

end

/-!
# A finite family of scalar coefficients

All displacements and all coefficient indices may be used in the
definition. For finite initial labels and initial tests the result
remains finite, as missing coefficients only contribute zero.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss

variable {s d : Nat} {μ ι K : Type} [Fintype μ] [DecidableEq μ] [Field K]
    (q : Block s μ → ι → Test (Local s d) K)

def rawSet : Set (MvPolynomial (Observation μ d) K) :=
  {f | ∃ e T i m, f = coeff m (raw e T (q e i))}

theorem rawSet_finite [Finite ι] : (rawSet q).Finite := by
  classical
  let C (e : Block s μ) (T : Finset μ) (i : ι) := raw e T (q e i)
  let L e T i := (fun m => coeff m (C e T i)) '' (↑(C e T i).support : Set _)
  have h : (⋃ e, ⋃ T, ⋃ i, L e T i).Finite :=
    Set.finite_iUnion fun e => Set.finite_iUnion fun T => Set.finite_iUnion fun i =>
      (Finset.finite_toSet _).image _
  apply (h.insert 0).subset
  rintro f ⟨e,T,i,m,rfl⟩
  by_cases hz : coeff m (C e T i) = 0
  · exact Or.inl hz
  · exact Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨T,Set.mem_iUnion.mpr
      ⟨i,m,mem_support_iff.mpr hz,rfl⟩⟩⟩)

theorem rawSet_degree {B : ℕ} (hb : ∀ e i, (q e i).totalDegree ≤ B) :
    ∀ f ∈ rawSet q, f.totalDegree ≤ B := by
  rintro f ⟨e,T,i,m,rfl⟩
  exact (raw_degree _ _ _ _).trans (hb e i)

end WSlope.High

end

/-!
# The local rank at the numerical point survives at a generic point

A minor nonzero at zero is a nonzero polynomial in the free chart
coordinates. Algebraic independence preserves that same minor.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss

variable {Ω I ι k E : Type} [Field k] [Field E] [Algebra k E]

omit [Algebra k E] in
theorem evaluate_slice (φ : k →+* E) (y : Ω → E) (p : MvPolynomial (Ω ⊕ I) k) :
    MvPolynomial.map (eval₂Hom φ y) (slice C (X : Ω → MvPolynomial Ω k) p) =
      slice φ y p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [slice_C,map_C,eval₂Hom_C,slice_C]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul]
    cases i with
    | inl i => rw [slice_left,map_C,eval₂Hom_X',slice_left]
    | inr i => rw [slice_right,map_X,slice_right]

theorem numeric_generic [Fintype I] [DecidableEq I] {known : I → Prop} {y : Ω → E}
    (hy : AlgebraicIndependent k y) (g : ι → MvPolynomial (Ω ⊕ I) k)
    (hg : Good known (fun i => slice (RingHom.id k) (0 : Ω → k) (g i))) :
    Good known (fun i => slice (algebraMap k E) y (g i)) := by
  classical
  obtain ⟨row,expo,hu⟩ := exists_minor known _ hg
  let H := fun i => slice C (X : Ω → MvPolynomial Ω k) (g i)
  let f := (systemMatrix known row expo H).det
  have hn : f ≠ 0 := by
    intro h
    apply hu.ne_zero
    have he := map_system_det known row expo (eval₂Hom (RingHom.id k) (0 : Ω → k)) H
    have hm : mapTests (eval₂Hom (RingHom.id k) (0 : Ω → k)) H =
        fun i => slice (RingHom.id k) (0 : Ω → k) (g i) :=
      funext fun i => evaluate_slice (RingHom.id k) (0 : Ω → k) (g i)
    rw [hm] at he
    rw [← he,show (systemMatrix known row expo H).det = 0 from h,map_zero]
  have hm : mapTests (eval₂Hom (algebraMap k E) y) H =
      fun i => slice (algebraMap k E) y (g i) :=
    funext fun i => evaluate_slice (algebraMap k E) y (g i)
  apply matrix_good known row expo
  rw [← hm,← map_system_det]
  apply isUnit_iff_ne_zero.mpr
  intro hz
  apply hn
  exact hy (show aeval y f = aeval y 0 by rw [map_zero,aeval_eq_eval₂Hom]; exact hz)

end WSlope.High

end

/-!
# The high-position hypothesis on every carrier

The inputs are a global family of normalized block tests, full response
rank at the numerical point, and the individual degree bound on the
underlying polynomial. They supply the entire third family at a generic
reference chart. Its tests have the prescribed degree and retain the
rank on every carrier, including the small carrier chosen by the search.
-/

noncomputable section
namespace WSlope.High.GlobalTests

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss
    Weighted.Hasse Weighted.Pivot WeightedCube.Carrier.Slot Module

variable {s d B : Nat} {Ω K k E Γ ι H : Type} [LinearOrder Ω] [Fintype Ω]
    [Field K] [Field k] [Field E] [Algebra k E] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {A : Finset Ω} {b : Ω → K}
    {p : MvPolynomial Ω K} {a : K}

variable (Q : GlobalTests s ι r A b p d a B) (hp : Bounded d p) (J : Finset Ω)
    {y : Ω → E}

private theorem same_value {α : Type} {p q : α → Prop} (x : Subtype p) (h : q x.val) :
    x.val = (⟨x.val,h⟩ : Subtype q).val := rfl

theorem local_value (e : Block s A) (i : ι) :
    (Q.probe e i).val = ((Q.atChart hp J).localTest e i).val := by
  exact same_value (Q.probe e i) (origin_integral r
    (integral_face hp e ∅ J (Q.probe e i).val (Q.probe e i).property))

theorem chart_detects (P : Normalized s ι r (samples A J d b p) a B)
    (heq : ∀ e i, (Q.probe e i).val = (P.localTest e i).val) (h : Q.GoodCenter) (hy : AlgebraicIndependent k y) :
    P.detectsAt y := by
  intro e
  let g := fun i => r.residue (noisy (blockPoint e J d b p) a)
    (P.localTest e i)

  have he : (fun i => slice (RingHom.id k) (0 : Ω → k) (g i)) =
      fun i => slice (RingHom.id k) (0 : Ω → k)
        (r.residue (noisy (blockPoint e Finset.univ d b p) a) (Q.probe e i)) :=
    funext fun i => common_response r e J b p a (Q.probe e i)
      (P.localTest e i) (heq e i)
  have hh : Good (Known s d) (fun i => slice (RingHom.id k) (0 : Ω → k) (g i)) := by
    rw [he]
    exact h e
  exact numeric_generic (known := Known s d) hy g hh

theorem detects (h : Q.GoodCenter) (hy : AlgebraicIndependent k y) :
    (Q.atChart hp J).detectsAt y :=
  Q.chart_detects J (Q.atChart hp J) (Q.local_value hp J) h hy

end WSlope.High.GlobalTests

end

/-!
# Retaining the actual third group

A normalized local test that is bounded on both ends after the
corresponding change of normalization supplies homogeneous scalar rows.
These tests and their scaled Hasse derivatives remain integral on
every other carrier. They include all the required high-position laws.
-/

noncomputable section
namespace WSlope.High.GlobalTests

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss WeightedCube.Carrier.Slot

variable {s d B : Nat} {Ω K k E Γ ι : Type} [LinearOrder Ω] [Fintype Ω]
    [Field K] [Field k] [Field E] [Algebra k E] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {A : Finset Ω} {b : Ω → K}
    {p : MvPolynomial Ω K} {a : K}

variable (Q : GlobalTests s ι r A b p d a B) (hp : Bounded d p) (J : Finset Ω)
    (y : Ω → E)

/-- Endpoint inequalities for each full, normalized block test. -/
def Interior : Prop :=
  ∀ e i, ∃ l t j, t ≠ 0 ∧ u t < u a ∧ u a < u l ∧
    Edge r (blockPoint e Finset.univ d b p) a l j (Q.probe e i).val ∧
    Edge r (blockPoint e Finset.univ d b p) a t j (Q.probe e i).val

def base : Set (MvPolynomial (Entry (n := d) A) K) :=
  rawSet fun e i => (Q.probe e i).val

include hp in
theorem bound : ∀ f ∈ Q.base, r.test (noisy (samples A J d b p) a) f ≤ 1 := by
  rintro _ ⟨e,T,i,m,rfl⟩
  exact move_test r hp e T J m (Q.probe e i).val (Q.probe e i).property

include hp in
theorem visible (h : Q.Interior) :
    ∀ f ∈ Q.base, r.visible (samples A J d b p) a y f := by
  rintro _ ⟨e,T,i,m,rfl⟩
  obtain ⟨l,t,j,ht,hta,hal,hl,hr⟩ := h e i
  let q := (Q.probe e i).val
  have hq := move_test r hp e T J m q (Q.probe e i).property
  exact ⟨hq,j,(edge_pure ht hta hal ⟨_,hq⟩
    (move_edge hp e T J m q hl) (move_edge hp e T J m q hr)).hom _ _⟩

omit [Fintype Ω] [LinearOrder Ω] in
theorem bound_sub {V I : Type} (Z : I → MvPolynomial Ω K) (δ : Ω → MvPolynomial V u.integer)
    (f : MvPolynomial I K) (h : r.test (noisy Z a) f ≤ 1) :
    r.test (noisy (sub δ ∘ Z) a) f ≤ 1 := by
  have he := sub_aeval (noisy Z a) (keep I δ)
  rw [noisy_sub] at he
  rw [Data.test_apply,← he,AlgHom.comp_apply]
  exact (sub_le (keep I δ) _).trans h

include hp in
theorem bound_at (b' : Ω → K) (hb : ∀ i, u (b' i - b i) ≤ 1) :
    ∀ f ∈ Q.base, r.test (noisy (samples A J d b' p) a) f ≤ 1 := by
  let x : Ω → u.integer := fun i => ⟨b' i - b i,hb i⟩
  have he : WeightedCube.Carrier.moved u b x = b' := by funext i; simp [WeightedCube.Carrier.moved,x]
  have hs := move_tuple u A J Finset.univ d b p x (Finset.subset_univ _)
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  rw [he] at hs
  rw [← hs]
  exact fun f hf => bound_sub _ _ _ (Q.bound hp Finset.univ f hf)

variable [Finite ι]

def kept (h : Q.Interior) : Kept r (samples A J d b p) a y B where
  base := Q.base
  finite := rawSet_finite _
  degree := rawSet_degree _ Q.degree
  hom := Q.visible hp J y h

theorem third (h : Q.Interior) :
    Third ((Q.atChart hp J).family y) ⊆ Set.range (Q.kept hp J y h).polys := by
  rintro _ ⟨e,T,_,i,m,rfl⟩
  let G := Q.atChart hp J
  have hm : (G.scalar e T i m).val ∈ Q.base :=
    ⟨e,T,i,m,congrArg (fun q => coeff m (raw e T q)) (Q.local_value hp J e i).symm⟩
  rw [← G.scalar_law y e T i m]
  exact (Q.kept hp J y h).has hm (G.scalar e T i m).property

end WSlope.High.GlobalTests

end

/-!
# Strictly more precision gives the same residue

A tuple of polynomial observations known to precision c gives the same
reduced tests at every strictly coarser representative. This applies to
all scalar tests, even after division by large normalization factors.
-/

noncomputable section
namespace WSlope.High

open MvPolynomial Weighted.Gauss

variable {K k Γ I V : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (Y Z : I → MvPolynomial V K)
    {a : K}

theorem strict_within {p : MvPolynomial V K} (h : norm u p < u a) :
    ∃ P : MvPolynomial V u.integer, p = C a * inc u V P ∧ MvPolynomial.map r.red P = 0 := by
  have ha := u.pos_iff.mp ((show 0 ≤ norm u p from zero_le').trans_lt h)
  obtain ⟨P,hP⟩ := within ha h.le
  refine ⟨P,hP,?_⟩
  by_contra hn
  have he := (red_nonzero r P).mp hn
  rw [hP,norm_C_mul,inc,he,mul_one] at h
  exact h.false

theorem strict_sub (h : ∀ i, norm u (Z i - Y i) < u a) :
    ∃ δ : V ⊕ I → MvPolynomial (V ⊕ I) u.integer,
      sub δ ∘ noisy Y a = noisy Z a ∧ ∀ p, r.specialize δ p = p := by
  choose d hd hr using fun i => strict_within r (h i)
  let δ : V ⊕ I → MvPolynomial (V ⊕ I) u.integer :=
    Sum.elim (fun i => X (.inl i)) (fun i => rename Sum.inl (d i) + X (.inr i))
  refine ⟨δ,?_,?_⟩
  · funext i
    rw [Function.comp_apply,noisy,map_add,map_mul,sub_C,sub_X,
      sub_rename δ Sum.inl Sum.inl (fun _ => rfl),noisy]
    have he : Z i = Y i + C a * inc u V (d i) := by rw [← hd]; exact (add_sub_cancel _ _).symm
    rw [he,map_add,map_mul,rename_C]
    simp only [δ,Sum.elim_inr,inc,map_add,map_rename,map_X,mul_add,add_assoc]
  · intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [Data.specialize]
    | add _ _ hf hg => rw [map_add,hf,hg]
    | mul_X _ i hf =>
      rw [map_mul,hf]
      cases i <;> simp [Data.specialize,δ,map_rename,hr]

theorem strict_residue (h : ∀ i, norm u (Z i - Y i) < u a)
    (p : (r.test (noisy Y a)).integer) (q : (r.test (noisy Z a)).integer)
    (he : p.val = q.val) :
    r.residue (noisy Y a) p = r.residue (noisy Z a) q := by
  obtain ⟨δ,hδ,hr⟩ := strict_sub r Y Z h
  exact (hr _).symm.trans (residue_at r _ _ δ hδ p q he)

end WSlope.High

end

/-!
# The residue response at a new numerical center

The old full-chart residue is evaluated at the reduced displacement.
Each response minor can therefore be maintained by an ordinary
polynomial nonvanishing condition, with an explicit degree bound.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss
open scoped Classical

variable {s d B : ℕ} {Ω I K k Γ ι : Type} [LinearOrder Ω] [Fintype Ω]
    [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {A : Finset Ω} {b b' : Ω → K}
    {p : MvPolynomial Ω K} {a : K}

variable (x : Ω → u.integer) (hx : WeightedCube.Carrier.moved u b x = b')

namespace GlobalTests

variable (Q : GlobalTests s ι r A b p d a B)

def response (e : Block s A) (i : ι) :=
  r.residue (noisy (blockPoint e Finset.univ d b p) a) (Q.probe e i)

end GlobalTests
end WSlope.High

end

/-!
# Rounding the input and then taking block observations

At an integral numerical point every observation preserves coefficient
precision. The proof applies before any normalization and uses no bound
on the total degree or the coefficients of the input itself.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss

variable {Ω R S K Γ : Type} [DecidableEq Ω] [CommRing R] [CommRing S]
    [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {s d : ℕ} {A : Finset Ω}

theorem samples_map (A J : Finset Ω) (d : ℕ) (b : Ω → R) (p : MvPolynomial Ω R)
    (φ : R →+* S) :
    MvPolynomial.map φ ∘ samples A J d b p =
      samples A J d (φ ∘ b) (MvPolynomial.map φ p) := by
  have he : MvPolynomial.map φ ∘ point (active J) b = point (active J) (φ ∘ b) :=
    funext fun i => map_point φ (active J) b i
  have hc : (MvPolynomial.map (σ := Ω) φ).comp C = C.comp φ :=
    RingHom.ext fun c => map_C _ _
  rw [map_samples,he,hc,samples,map_map]

theorem samples_integral (A J : Finset Ω) (d : ℕ) (b : Ω → u.integer)
    (p : MvPolynomial Ω u.integer) (i : Rows A d ⊕ A) :
    norm u (samples A J d (u.integer.subtype ∘ b) (inc u Ω p) i) ≤ 1 := by
  rw [inc,← samples_map]
  exact integral _

theorem samples_sub (A J : Finset Ω) (d : ℕ) (b : Ω → R)
    (p q z : MvPolynomial Ω R) (c : R) (he : q-p = C c * z) (i : Rows A d) :
    samples A J d b q (.inl i) - samples A J d b p (.inl i) =
      C c * samples A J d b z (.inl i) := by
  let g := WeightedCube.Table.joint (active A) (active J) b
  have hc : g (C c) = C (C c) := by simp [g,WeightedCube.Table.joint,localize]
  change coeff (exponent A d i) (g q) - coeff (exponent A d i) (g p) =
    C c * coeff (exponent A d i) (g z)
  rw [← coeff_sub,← map_sub,he,map_mul,hc,coeff_C_mul]

theorem samples_close (A J : Finset Ω) (d : ℕ) (b : Ω → u.integer)
    {p q : MvPolynomial Ω K} {c : K} (hc : c ≠ 0) (he : norm u (q-p) ≤ u c)
    (i : Rows A d ⊕ A) :
    norm u (samples A J d (u.integer.subtype ∘ b) q i -
      samples A J d (u.integer.subtype ∘ b) p i) ≤ u c := by
  obtain ⟨P,hP⟩ := within hc he
  cases i with
  | inl i =>
    rw [samples_sub _ _ _ _ _ _ _ _ hP i,norm_C_mul]
    exact mul_le_of_le_one_right zero_le' (samples_integral A J d b P _)
  | inr i =>
    simp only [samples,data,Sum.elim_inr,sub_self,norm_zero]
    exact zero_le'

theorem block_close [Fintype Ω] (e : Block s A) (b : Ω → u.integer)
    {p q : MvPolynomial Ω K} {c : K} (hc : c ≠ 0) (he : norm u (q-p) ≤ u c)
    (i : Local s d) :
    norm u (blockPoint e Finset.univ d (u.integer.subtype ∘ b) q i -
      blockPoint e Finset.univ d (u.integer.subtype ∘ b) p i) ≤ u c :=
  samples_close A Finset.univ d b hc he (.inl (insertLocal e i))

end WSlope.High

end

/-!
# Transport of all third-group certificates through truncation

Let c be the precision retained in the input. Each representative a is
strictly coarser, and both endpoints are no finer than c. A family of
tests on the full input therefore supplies the same tests, with the
same numerical response, on its truncation.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss

variable {Ω K k Γ ι : Type} [LinearOrder Ω] [Fintype Ω]
    [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {s d B : ℕ}
    {p q : MvPolynomial Ω K} {c a : K}
    {b : Ω → u.integer} {A : Finset Ω}

variable (hc : c ≠ 0) (he : norm u (q-p) ≤ u c)

include hc he in
theorem round_integral (ha : u c ≤ u a)
    (e : Block s A) (f : Test (Local s d) K)
    (h : r.test (noisy (blockPoint e Finset.univ d (u.integer.subtype ∘ b) p) a) f ≤ 1) :
    r.test (noisy (blockPoint e Finset.univ d (u.integer.subtype ∘ b) q) a) f ≤ 1 := by
  rw [Data.test_apply,coarse_eq _ _ hc (block_close e b hc he) ha]
  exact h

namespace GlobalTests

variable (Q : GlobalTests s ι r A (u.integer.subtype ∘ b) p d a B)
    (ha : u c < u a)

def rounded : GlobalTests s ι r A (u.integer.subtype ∘ b) q d a B where
  probe e i := ⟨_,round_integral hc he ha.le e (Q.probe e i).val (Q.probe e i).property⟩
  degree := Q.degree

private theorem projection {α : Type} {p q : α → Prop} (x : Subtype p) (h : q x.val) :
    x.val = (⟨x.val,h⟩ : Subtype q).val := rfl

theorem rounded_value (e : Block s A) (i : ι) :
    (Q.probe e i).val = ((Q.rounded hc he ha).probe e i).val :=
  projection (Q.probe e i) (round_integral hc he ha.le e
    (Q.probe e i).val (Q.probe e i).property)

theorem rounded_response (e : Block s A) (i : ι) :
    Q.response e i = (Q.rounded hc he ha).response e i :=
  strict_residue r _ _ (fun j => (block_close e b hc he j).trans_lt ha)
    (Q.probe e i) ((Q.rounded hc he ha).probe e i) (Q.rounded_value hc he ha e i)

theorem rounded_good (hg : Q.GoodCenter) : (Q.rounded hc he ha).GoodCenter := by
  intro e
  have hh : (Q.rounded hc he ha).response e = Q.response e :=
    funext fun i => (Q.rounded_response hc he ha e i).symm
  change Good (Known s d) (fun i => slice (RingHom.id k) 0 ((Q.rounded hc he ha).response e i))
  rw [hh]
  exact hg e

def InteriorAt (c : K) : Prop :=
  ∀ e i, ∃ l t j, u c ≤ u t ∧ u t < u a ∧ u a < u l ∧
    Edge r (blockPoint e Finset.univ d (u.integer.subtype ∘ b) p) a l j (Q.probe e i).val ∧
    Edge r (blockPoint e Finset.univ d (u.integer.subtype ∘ b) p) a t j (Q.probe e i).val

theorem rounded_interior (hi : Q.InteriorAt c) : (Q.rounded hc he ha).Interior := by
  intro e i
  obtain ⟨l,t,j,ht,hta,hal,hl,hr⟩ := hi e i
  rw [← Q.rounded_value hc he ha e i]
  have hn := u.pos_iff.mp ((u.pos_iff.mpr hc).trans_le ht)
  exact ⟨l,t,j,hn,hta,hal,round_integral hc he (ha.trans hal).le e _ hl,
    round_integral hc he ht e _ hr⟩

end GlobalTests
end WSlope.High

end

/-!
# Connecting the two descriptions of the numerical response

Specializing the ambient displacements to zero gives the ordinary
univariate-precision Gauss noise. Taking the residue commutes with
this specialization. No lower-bound hypothesis at the new numerical
point is needed.
-/

noncomputable section
namespace WSlope.High

open MvPolynomial Weighted.Gauss WScaling.Change

variable {Ω I R S K k Γ : Type} [CommRing R] [CommRing S] [Field K] [Field k]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}

theorem map_zero_slice (φ : R →+* S) (p : MvPolynomial (Ω ⊕ I) R) :
    MvPolynomial.map φ (slice (RingHom.id R) (0 : Ω → R) p) =
      slice (RingHom.id S) (0 : Ω → S) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul]
    cases i <;> simp

theorem slice_inl (p : MvPolynomial Ω K) :
    slice (I := I) (RingHom.id K) (0 : Ω → K) (rename Sum.inl p) =
      C (MvPolynomial.eval 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ i hf => rw [map_mul,map_mul,hf,map_mul,map_mul]; simp

variable (Z : I → MvPolynomial Ω K) (a : K)

theorem zero_noise (p : MvPolynomial I K) :
    slice (RingHom.id K) (0 : Ω → K) (aeval (noisy Z a) p) =
      WScaling.Change.noise (RingHom.id K) (MvPolynomial.eval 0 ∘ Z) a p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,MvPolynomial.algebraMap_eq,slice_C,noise_C]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul,aeval_X,noise_X,Weighted.Gauss.noisy,map_add,slice_inl,map_mul,
      slice_C,slice_right]
    rfl

variable (r : Data u k) (p : (r.test (noisy Z a)).integer)

theorem form_noise :
    inc u I (slice (RingHom.id u.integer) (0 : Ω → u.integer) (r.form (noisy Z a) p)) =
      WScaling.Change.noise (RingHom.id K) (MvPolynomial.eval 0 ∘ Z) a p.val := by
  rw [inc,map_zero_slice,← zero_noise,← r.form_spec]
  rfl

theorem center_integral :
    disc (Gauge.ofVal u) (RingHom.id K) (MvPolynomial.eval 0 ∘ Z) a p.val ≤ 1 := by
  rw [disc,← form_noise Z a r p]
  exact integral _

theorem center_response :
    slice (RingHom.id k) (0 : Ω → k) (r.residue (noisy Z a) p) =
      reduced r.red _ (center_integral Z a r p) := by
  let f := slice (RingHom.id u.integer) (0 : Ω → u.integer) (r.form (noisy Z a) p)
  have he : (integral_lift _ (center_integral Z a r p)).choose = f :=
    MvPolynomial.map_injective _ u.integer.subtype_injective
      ((integral_lift _ (center_integral Z a r p)).choose_spec.trans (form_noise Z a r p).symm)
  rw [reduced,he]
  exact (map_zero_slice r.red (r.form (noisy Z a) p)).symm

end WSlope.High

end

/-!
# Exact correspondence with the numerical gradient minors

The gradient minors over the valuation field used in the signed-weight
step give exactly the residue rank condition on normalized probes.
Only integrality on the full chart is required.
-/

noncomputable section
namespace WSlope.High

open MvPolynomial Weighted.Gauss WScaling.Change Global

variable {Ω I ι K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (Z : I → MvPolynomial Ω K) (a : K)
    (p : ι → (r.test (noisy Z a)).integer) [Fintype I] [DecidableEq I]
    (known : I → Prop) [DecidablePred known]

omit [Fintype I] [DecidablePred known] in
theorem numerical_minor (w : Choice ι (Missing known) I) :
    (reducedGradient r.red (fun i => (p i).val) (missing known)
      (fun i => center_integral Z a r (p i))).submatrix w id =
    systemMatrix known (fun j => (w j).1) (fun j => (w j).2)
      (fun i => slice (RingHom.id k) (0 : Ω → k) (r.residue (noisy Z a) (p i))) := by
  ext i j
  simp only [Matrix.submatrix_apply,reducedGradient,Matrix.of_apply,systemMatrix,entry,
    tangent_unit,id_eq,missing,center_response]

theorem numerical_rank :
    MinorAt (Gauge.ofVal u) (gradient (RingHom.id K) (MvPolynomial.eval 0 ∘ Z) a
      (fun i => (p i).val) (missing known)) 1 ↔
    Good known (fun i => slice (RingHom.id k) (0 : Ω → k)
      (r.residue (noisy Z a) (p i))) := by
  rw [witness_iff_independent r.red r.unit _ _ (fun i => center_integral Z a r (p i)),
    independent_iff_picked]
  constructor
  · rintro ⟨w,hw⟩
    rw [numerical_minor r Z a p known w] at hw
    exact matrix_good known _ _ _ (isUnit_iff_ne_zero.mpr hw)
  · intro h
    obtain ⟨row,expo,hu⟩ := exists_minor known _ h
    refine ⟨fun i => (row i,expo i),?_⟩
    rw [numerical_minor r Z a p known]
    exact hu.ne_zero

open WeightedCube.Carrier
open scoped Classical

omit [Fintype I] [DecidableEq I] in
theorem GlobalTests.good_iff [LinearOrder Ω] [Fintype Ω]
    {s d B : ℕ} {A : Finset Ω} {b : Ω → K} {F : MvPolynomial Ω K}
    (Q : GlobalTests s ι r A b F d a B) :
    Q.GoodCenter ↔ ∀ e, MinorAt (Gauge.ofVal u)
      (gradient (RingHom.id K) (MvPolynomial.eval 0 ∘ blockPoint e Finset.univ d b F) a
        (fun i => (Q.probe e i).val) (missing (Known s d))) 1 :=
  forall_congr' fun e => (numerical_rank r _ a (Q.probe e) (Known s d)).symm

end WSlope.High

end

/-!
# Third-group certificates from the actual numerical inequalities

The input consists of normalized scalar polynomials for each block.
Their norms are bounded on the full chart and both endpoints of
the slope interval. A single numerical gradient minor per block
suffices to construct the third group after truncation.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss WScaling.Change
open scoped Classical

variable {Ω K k Γ ι : Type} [LinearOrder Ω] [Fintype Ω]
    [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {s d B : ℕ} {A : Finset Ω}
    {b : Ω → u.integer} {p q : MvPolynomial Ω K} {a c : K}

abbrev ambient (b : Ω → u.integer) (p : MvPolynomial Ω K) (e : Block s A) (d : ℕ) :=
  blockPoint e Finset.univ d (u.integer.subtype ∘ b) p

structure Physical (s : ℕ) (ι : Type) (u : Valuation K Γ) (A : Finset Ω)
    (b : Ω → u.integer) (p : MvPolynomial Ω K) (d : ℕ) (a c : K) (B : ℕ) where
  f : Block s A → ι → Test (Local s d) K
  degree : ∀ e i, (f e i).totalDegree ≤ B
  whole : ∀ e i, disc ((Gauge.ofVal u).poly Ω) C (ambient b p e d) a (f e i) ≤ 1
  edges : ∀ e i, ∃ l t : K, ∃ j : ℕ, u c ≤ u t ∧ u t < u a ∧ u a < u l ∧
    disc ((Gauge.ofVal u).poly Ω) C (ambient b p e d) l (C ((a/l)^j) * f e i) ≤ 1 ∧
    disc ((Gauge.ofVal u).poly Ω) C (ambient b p e d) t (C ((a/t)^j) * f e i) ≤ 1
  rank : ∀ e, MinorAt (Gauge.ofVal u) (gradient (RingHom.id K)
    (MvPolynomial.eval 0 ∘ ambient b p e d) a (f e) (missing (Known s d))) 1

namespace Physical

variable (F : Physical s ι u A b p d a c B) (r : Data u k)
    (hc : c ≠ 0) (he : norm u (q-p) ≤ u c) (ha : u c < u a)

def probes : GlobalTests s ι r A (u.integer.subtype ∘ b) p d a B where
  probe e i := ⟨F.f e i,by
    have h := F.whole e i
    rw [gauss_noisy] at h
    exact h⟩
  degree := F.degree

theorem good : (F.probes r).GoodCenter :=
  ((F.probes r).good_iff r a).mpr F.rank

theorem interior : (F.probes r).InteriorAt c := by
  intro e i
  obtain ⟨l,t,j,ht,hta,hal,hl,hr⟩ := F.edges e i
  rw [gauss_noisy] at hl hr
  exact ⟨l,t,j,ht,hta,hal,hl,hr⟩

def tests : GlobalTests s ι r A (u.integer.subtype ∘ b) q d a B :=
  (F.probes r).rounded hc he ha

theorem tests_good : (F.tests r hc he ha).GoodCenter :=
  (F.probes r).rounded_good hc he ha (F.good r)

theorem tests_interior : (F.tests r hc he ha).Interior :=
  (F.probes r).rounded_interior hc he ha (F.interior r)

end Physical
end WSlope.High

end

/-!
# Slopes of scalar probes on the integer mesh

The raw polynomial and the chart are over a discrete subfield. Its
normalization factor may lie in the entire valued field. A coefficient
attaining the Gauss norm at the sample supplies a single slope valid
simultaneously at all endpoints declared safe by the mesh.
-/

noncomputable section
namespace WSlope.High

open MvPolynomial Weighted.Gauss

variable {K k Γ I V : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {F : Subfield K} {H : ℕ} {a t x : K}
    {Y : I → MvPolynomial V K} {f : MvPolynomial I K}

theorem relative_moves (hy : ∀ i, Over F (Y i)) (hf : Over F f) (hd : f.totalDegree ≤ H)
    {j : ℕ} (hj : j ≤ H) (hx : x ∈ F) (hs : Safe u F H a t)
    (h : norm u (aeval (noisy Y a) f) ≤ u x * u a ^ j) :
    norm u (aeval (noisy Y t) f) ≤ u x * u t ^ j := by
  rw [norm_le_iff] at h ⊢
  intro m
  have he := h m
  rw [noisy_coeff Y a,u.map_mul,u.map_pow] at he
  rw [noisy_coeff Y t,u.map_mul,u.map_pow]
  by_cases hm : coeff m (aeval (noisy Y 1) f) = 0
  · rw [hm,u.map_zero,zero_mul]
    exact zero_le'
  exact hs _ ((hf.eval_noisy hy).coeff_mem m) _ hx _
    ((Limited.noisy Y 1 f m hm).trans hd) _ hj he

theorem scalar_line (u : Valuation K Γ) (a : K)
    (hy : ∀ i, Over F (Y i)) (hf : Over F f) (hd : f.totalDegree ≤ H) :
    ∃ x ∈ F, ∃ j ≤ H, norm u (aeval (noisy Y a) f) = u x * u a ^ j := by
  obtain ⟨m,hm⟩ := attains u (aeval (noisy Y a) f)
  rw [noisy_coeff Y a,u.map_mul,u.map_pow] at hm
  by_cases h : coeff m (aeval (noisy Y 1) f) = 0
  · rw [h,u.map_zero,zero_mul] at hm
    exact ⟨0,F.zero_mem,0,Nat.zero_le _,by rw [hm,u.map_zero,zero_mul]⟩
  exact ⟨_,(hf.eval_noisy hy).coeff_mem m,_,(Limited.noisy Y 1 f m h).trans hd,hm⟩

theorem scaled_edge {z : K} {j : ℕ} (ht : t ≠ 0)
    (htest : norm u (aeval (noisy Y t) f) ≤ u x * u t ^ j)
    (h : u z * (u x * u a ^ j) ≤ 1) : Edge r Y a t j (C z * f) := by
  rw [Edge,map_mul,map_mul,r.test_C,r.test_C,Data.test_apply,u.map_pow,u.map_div]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htest (show 0 ≤ u z from zero_le'))
    (show 0 ≤ (u a / u t) ^ j from zero_le'))
  rw [mul_left_comm _ (u z),mul_left_comm _ (u x),← mul_pow,
    div_mul_cancel₀ _ (u.pos_iff.mpr ht).ne']
  exact h

theorem automatic_edges {z : K} (hy : ∀ i, Over F (Y i)) (hf : Over F f)
    (hd : f.totalDegree ≤ H) (h : r.test (noisy Y a) (C z * f) ≤ 1) :
    ∃ j ≤ H, ∀ t, t ≠ 0 → Safe u F H a t → Edge r Y a t j (C z * f) := by
  obtain ⟨x,hx,j,hj,he⟩ := scalar_line u a hy hf hd
  rw [map_mul,r.test_C,Data.test_apply,he] at h
  exact ⟨j,hj,fun _ ht hs => scaled_edge ht
    (relative_moves hy hf hd hj hx hs he.le) h⟩

end WSlope.High

end
