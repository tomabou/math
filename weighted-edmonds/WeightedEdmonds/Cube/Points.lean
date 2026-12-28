import WeightedEdmonds.Cube.Subtables

/-!
# Equality on the actual monomial probes

Keep the ordering and finite indexing of the monomial basis fixed
across all three charts. In particular the chosen ordering is separate
from any ordering of the generators themselves.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree.Slots

open MvPolynomial Minor Lift Carrier
open scoped Classical
attribute [local instance] Carrier.testFinite

variable {σ E L L' L₂ F F' F₂ Γ : Type}
    [Field L] [Field L'] [Field L₂] [Field F] [Field F'] [Field F₂] [LinearOrder Γ]
    [Fintype E] {O : Subring L} {O' : Subring L'} {O₂ : Subring L₂}
    (π : O →+* F) (π' : O' →+* F') (π₂ : O₂ →+* F₂)
    (ν : L → Γ) (ν' : L' → Γ) (ν₂ : L₂ → Γ)
    (s : L) (s' : L') (s₂ : L₂)
    (g : E → MvPolynomial σ L) (g' : E → MvPolynomial σ L') (g₂ : E → MvPolynomial σ L₂) (B : ℕ)

def Same : Prop := Matched ν ν' (monomials s g B) (monomials s' g' B)

theorem same_simultaneous (hν : Compares O.subtype ν) (hν' : Compares O'.subtype ν')
    (hν₂ : Compares O₂.subtype ν₂) (hs : s ≠ 0) (hs' : s' ≠ 0) (hs₂ : s₂ ≠ 0)
    (h₁ : Same ν ν' s s' g g' B) (h₂ : Same ν ν₂ s s₂ g g₂ B) :
    Nonempty (Simultaneous π π' π₂ ν ν' ν₂ s s' s₂ g g' g₂ B) :=
  simultaneous π π' π₂ ν ν' ν₂ s s' s₂ g g' g₂ B hν hν' hν₂ hs hs' hs₂ h₁ h₂

end WeightedCube.NoiseFree.Slots

end

/-!
# Building the comparison certificate from the two lists of minor values

The candidate generators on the shifted chart have the same row type
as the reference augmented list. The monomial test rows, sampled
columns and three normalized residue matrices are supplied by the
construction. No matrix realization is an input of this theorem.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table.Positions

open MvPolynomial Minor Lift Jet Jet.Action NoiseFree
open scoped Classical
attribute [local instance] Carrier.testFinite

variable {α σ I K F₂ L₂ Γ : Type} [Field K] [Field F₂] [Field L₂]
    [Fintype I] [Fintype α] [Fintype σ] [DecidableEq σ] [LinearOrder Γ]
    {O₂ : Subring L₂} {D M B : ℕ}

def testEq (E : Type) (B : ℕ) : DecidableEq (Carrier.supportSet E B) := inferInstance

structure Sampled (P : Positions I α) (ρ : α → Option σ) (A₂ : Chart I K O₂)
    (π₂ : O₂ →+* F₂) (ν₂ : L₂ → Γ) (D M B : ℕ) where
  T : Type
  Ξ : Type
  F : Type
  F' : Type
  L : Type
  L' : Type
  [ft : Fintype T]
  [fξ : Fintype Ξ]
  [decd : DecidableEq (Index I D)]
  [ff : Field F]
  [ff' : Field F']
  [fl : Field L]
  [fl' : Field L']
  [alg : Algebra (Params σ F) F']
  [frac : IsFractionRing (Params σ F) F']
  O : Subring L
  O' : Subring L'
  ν : L → Γ
  ν' : L' → Γ
  R : ℕ
  u : ℕ
  π : O →+* F
  π' : O' →+* F'
  G : Gauss I K O
  A' : Chart I K O'
  hπ : ∀ x, π x ≠ 0 ↔ IsUnit x
  hsurj : Function.Surjective π
  hπ' : ∀ x, π' x ≠ 0 ↔ IsUnit x
  hsurj' : Function.Surjective π'
  hν : Compares O.subtype ν
  hν' : Compares O'.subtype ν'
  hn : 1 ≤ Fintype.card I
  hM : Fintype.card I ^ D ≤ M
  hmD : D ≤ M
  hy₀ : ∀ i, G.y i ∈ O
  hs : G.s ≠ 0
  hv : G.SameValues
  g : I → MvPolynomial Ξ K
  hg : ∀ i, (g i).totalDegree ≤ u
  x : Ξ → L
  hb : ∀ i, eval₂Hom G.ι x (g i) = G.b i
  hcount : (Fintype.card Ξ + u * (R+1)).choose (u * (R+1)) < 2 ^ (R+1)
  f : T → MvPolynomial I L
  hspan : G.chart.layer M = Submodule.span O (Set.range f)
  p : Index I D → T
  hp : Optimal ν (coefficients D f) p
  ψ : L →+* L'
  κ : O →+* O'
  hκ : ∀ a, (κ a : L') = ψ (a : L)
  hι : A'.ι = ψ.comp G.ι
  hφ : ∀ a, π' (κ a) = baseMap σ F F' (π a)
  r : σ → O'
  hr : π' ∘ r = generic σ F F'
  hy : A'.y = (P.tr (fill ρ (O'.subtype ∘ r))).mulVec (ψ ∘ G.y)
  horbit : NoiseBound G (P.family ρ K) M
  u' : Option (Index I D) → I → L'
  hu' : ∀ j, ∃ c : O', (fun i => u' j i - c.val * A'.y i) ∈ A'.Lambda D M
  hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ
  hπ₂ : ∀ x, π₂ x ≠ 0 ↔ IsUnit x
  hν₂ : Compares O₂.subtype ν₂
  hs₂ : A₂.s ≠ 0
  f₂ : T → MvPolynomial I L₂
  ht : ∀ t, f₂ t ∈ A₂.layer M
  hfvals : ν (cols (coefficients D f) p).det = ν₂ (cols (coefficients D f₂) p).det
  hz : ν 0 = ν₂ 0
  first : Slots.Same ν ν' (G.ι G.s) (ψ (G.ι G.s))
    (generators (P.mask ρ O) (augmented G.y f p)) (generators (P.mask ρ O') u') B
  second : Slots.Same ν ν₂ (G.ι G.s) (A₂.ι A₂.s)
    (generators (P.mask ρ O) (augmented G.y f p)) (generators (P.mask ρ O₂) (augmented A₂.y f₂ p)) B

variable {P : Positions I α} {ρ : α → Option σ} {A₂ : Chart I K O₂}
    {π₂ : O₂ →+* F₂} {ν₂ : L₂ → Γ}

omit [Fintype α] [DecidableEq σ] in
theorem Sampled.realize (c : Sampled P ρ A₂ π₂ ν₂ D M B) :
    Nonempty (Evidence P ρ A₂ π₂ ν₂ D M B) := by
  obtain @⟨T,Ξ,F,F',L,L',ft,fξ,decd,ff,ff',fl,fl',alg,frac,
    O,O',ν,ν',R,u,π,π',G,A',hπ,hsurj,hπ',hsurj',hν,hν',hn,hM,hmD,hy₀,
    hs,hv,g,hg,x,hb,hcount,f,hspan,p,hp,ψ,κ,hκ,hι,hφ,r,hr,hy,horbit,u',hu',
    hsize,hπ₂,hν₂,hs₂,f₂,ht,hfvals,hz,first,second⟩ := c
  have hs₀ := (map_ne_zero_iff G.ι G.ι.injective).mpr hs
  have hs₁ := (map_ne_zero_iff ψ ψ.injective).mpr hs₀
  have hs₂' := (map_ne_zero_iff A₂.ι A₂.ι.injective).mpr hs₂
  let g₀ := generators (P.mask ρ O) (augmented G.y f p)
  let g₁ := generators (P.mask ρ O') u'
  let g₂ := generators (P.mask ρ O₂) (augmented A₂.y f₂ p)
  obtain ⟨C⟩ := Slots.same_simultaneous π π' π₂ ν ν' ν₂ (G.ι G.s) (ψ (G.ι G.s)) (A₂.ι A₂.s)
    g₀ g₁ g₂ B
    hν hν' hν₂ hs₀ hs₁ hs₂' first second
  let E := Option (Index I D)
  let U := Slots.fromPairs C.A
  let S := Slots.constants C.A
  let M₀ := U.matrix S (Slots.monomials (G.ι G.s) g₀ B)
  let M₁ := U.matrix S (Slots.monomials (ψ (G.ι G.s)) g₁ B)
  let M₂ := U.matrix S (Slots.monomials (A₂.ι A₂.s) g₂ B)
  exact ⟨@Evidence.mk α σ I K F₂ L₂ Γ _ _ _ _ _ _ O₂ P ρ A₂ π₂ ν₂ D M B
    T E (Carrier.supportSet E B) (Slots.nonconstant C.A) Ξ F F' L L'
    ft (Carrier.testFinite E B) (inferInstanceAs (Fintype ↥(Slots.nonconstant C.A))) fξ (testEq E B) decd ff ff' fl fl' alg frac O O' ν ν' (Slots.constants C.A) R u π π'
    M₀ C.R M₁ C.R' M₂ C.R₂ G A' hπ hsurj hπ' hsurj' hν hν' hn hM hmD hy₀ hs hv
    g hg x hb hcount f hspan p hp ψ κ hκ hι hφ r hr hy horbit u' hu' C.hm C.hm'
    (Slots.fromPairs C.A) C.hc C.ha (U.basis O') C.hrow C.hvals hsize hπ₂ hν₂ C.hm₂
    C.hmvals f₂ ht hfvals hz C.hc₂⟩

end WeightedCube.Table.Positions

end

/-!
# Shifted generators from a second optimal minor

The augmented inverse list consists of the point itself and coordinate
images of bounded linear functionals. A second minimum minor constructs
such a list on any shifted chart with the same finite test bounds.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet.Chart

open MvPolynomial Minor

variable {I K L T Γ : Type} [Field K] [Field L] [LinearOrder Γ] {O : Subring L}
    [Fintype I] [Fintype T] {D M : ℕ} [DecidableEq (Index I D)]
    (A : Chart I K O) {ν : L → Γ} (hν : Compares O.subtype ν)
    (hy : ∀ i, A.y i ∈ O) (hm : D ≤ M)
    (f : T → MvPolynomial I L) (hspan : A.layer M = Submodule.span O (Set.range f))

include hν hy hm hspan in
theorem inverse_list (p : Index I D → T) (hp : Optimal ν (coefficients D f) p)
    (j : Option (Index I D)) :
    ∃ c : O, (fun i => augmented A.y f p j i - c.val * A.y i) ∈ A.Lambda D M := by
  cases j with
  | none =>
    refine ⟨1,fun _ => 0,?_,?_⟩
    · intro q _
      simp [functional]
    · intro i
      simp [augmented,functional]
  | some j =>
    have hi := A.independent_coefficients hy hm hspan.le
    obtain ⟨N,hN⟩ := normalize hν hp (optimal_ne_zero hν hi hp)
    refine ⟨0,_,A.inverse_bounded hspan hN j,?_⟩
    intro i
    simp [augmented,output]

end WeightedCube.Jet.Chart

end

/-!
# The finite spanning family of the test filtration

Use the same scalar tests for the reference point, its generic shift and
the comparison point. A single maximizing minor determines these tests.
At any point detecting the same integral tests, their centered versions
span the entire integral layer.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss Jet
open scoped Classical

variable {K Γ k L : Type} [Field K] [Field k] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    (r : Data u k) {U I T : Type} [Fintype T] [DecidableEq T] {M : ℕ}
    (b : Module.Basis T K (restrictTotalDegree I K M))
    (Y : I → MvPolynomial U K) (e : T → U ⊕ I →₀ ℕ) {s : K}
    {O : Subring L} (A : Chart I K O)

def rows (s : K) (A : Chart I K O) (t : T) : MvPolynomial I L :=
  Jet.center A.ι A.y (frame b Y e s t).val

def ReadsIntegral (A : Chart I K O) (u : Valuation K Γ)
    (Y : I → MvPolynomial U K) (s : K) (M : ℕ) : Prop :=
  ∀ p : MvPolynomial I K, p.totalDegree ≤ M →
    (eval₂Hom A.ι A.y p ∈ O ↔ norm u (aeval (noisy Y s) p) ≤ 1)

theorem reads_observed (M : ℕ) :
    ReadsIntegral (observed r Y s).chart u Y s M :=
  fun p _ => integral_test r Y s p

theorem rows_contained (hs : s ≠ 0) (h : Wins u b Y s e)
    (hA : ∀ p : MvPolynomial I K, p.totalDegree ≤ M →
      norm u (aeval (noisy Y s) p) ≤ 1 → eval₂Hom A.ι A.y p ∈ O)
    (t : T) : rows b Y e s A t ∈ A.layer M := by
  have hd := (mem_restrictTotalDegree _ _ _).mp (frame b Y e s t).property
  exact A.test_mem ⟨hd,hA _ hd (frame_integral b Y e hs h t)⟩

theorem rows_span (hs : s ≠ 0) (h : Wins u b Y s e) (hA : ReadsIntegral A u Y s M)
    (hc : ∀ c : K, u c ≤ 1 → A.ι c ∈ O) :
    A.layer M = Submodule.span O (Set.range (rows b Y e s A)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have hv := (hA p hp.1).mp hp.2
    let q : restrictTotalDegree I K M := ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp.1⟩
    let c (i : T) := coeff (e i) (aeval (noisy Y s) p)
    have hi (i : T) : A.ι (c i) ∈ O := hc _ ((norm_le_iff u).mp hv (e i))
    have hx := congrArg (restrictTotalDegree I K M).subtype
      (frame_expand b Y e (Wins.ne_zero b Y e hs h) q)
    rw [map_sum] at hx
    change p = ∑ i, c i • (frame b Y e s i).val at hx
    rw [hx,map_sum]
    apply Submodule.sum_mem
    intro i _
    have ht := Submodule.subset_span (R := O) (Set.mem_range_self (f := rows b Y e s A) i)
    have hh := Submodule.smul_mem _ (⟨A.ι (c i),hi i⟩ : O) ht
    rw [Subring.smul_def,smul_eq_C_mul] at hh
    rw [smul_eq_C_mul,map_mul,Jet.center,eval₂Hom_C,RingHom.comp_apply]
    exact hh
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact rows_contained b Y e A hs h (fun p hp => (hA p hp).mpr) t

theorem observed_span (hs : s ≠ 0) (h : Wins u b Y s e) :
    (observed r Y s).chart.layer M = Submodule.span (extVal r _).integer
      (Set.range (rows b Y e s (observed r Y s).chart)) := by
  apply rows_span b Y e _ hs h (reads_observed r Y M)
  intro c hc
  change (observed r Y s).ι c ∈ (extVal r _).integer
  rw [Valuation.mem_integer_iff,scalar,map_const]
  exact hc

end WeightedCube.Vars

end

/-!
# Scalar polynomial probes for the first matrix

The entries of the positive jet matrix are Taylor coefficients of the
chosen scalar tests. Its minors are themselves tests in the unevaluated
point.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Jet Minor GuardDegree Passage

variable {I T K L : Type} [Field K] [Field L] [Fintype I] {D M : ℕ}
    [DecidableEq (Index I D)] (f : T → MvPolynomial I K)
    (p : Index I D → T) (ι : K →+* L) (z : I → L)

def jet : Matrix (Index I D) (Index I D) (MvPolynomial I K) :=
  Matrix.of fun i j => coeff i.d (taylor 1 (f (p j)))

omit [Fintype I] [DecidableEq (Index I D)] in
theorem mapped_taylor (a : MvPolynomial I K) :
    MvPolynomial.map (eval₂Hom ι z) (taylor 1 a) = center ι z a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp only [taylor,center,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,ha,taylor,eval₂Hom_X',map_add,map_mul,map_C,
      eval₂Hom_X',map_C,eval₂Hom_C,map_one,map_one,one_mul,map_X,
      center,eval₂Hom_X']

theorem jet_map :
    (eval₂Hom ι z).mapMatrix (jet f p) = cols (coefficients D (center ι z ∘ f)) p := by
  ext i j
  change eval₂Hom ι z (coeff i.d (taylor 1 (f (p j)))) = coeff i.d (center ι z (f (p j)))
  rw [← coeff_map,mapped_taylor]

theorem jet_eval :
    eval₂Hom ι z (jet f p).det = (cols (coefficients D (center ι z ∘ f)) p).det := by
  rw [RingHom.map_det,jet_map]

omit [Fintype I] [DecidableEq (Index I D)] in
theorem entries (hd : ∀ t, (f t).totalDegree ≤ M) (i j : Index I D) :
    totalDegree (jet f p i j) ≤ M-1 := by
  change totalDegree (coeff i.d (taylor 1 (f (p j)))) ≤ M-1
  by_cases h : coeff i.d (taylor 1 (f (p j))) = 0
  · rw [h,totalDegree_zero]
    exact Nat.zero_le _
  · have hu := (taylor_joint 1 (f (p j)) _ h).trans (hd (p j))
    have hn := size_ne_zero i.ne
    omega

theorem jet_degree (hd : ∀ t, (f t).totalDegree ≤ M) :
    totalDegree (jet f p).det ≤ Fintype.card (Index I D) * (M-1) :=
  determinant _ (entries f p hd)

end WeightedCube.Probe

end

/-!
# The generic internal shift

Adjoin independent displacement parameters to the field of the reference
chart. The shifted point is the actual polynomial table action. The
coefficient criterion and specialization at zero identify its bounded
integral tests whenever the source orbit is integral.

The auxiliary chart only uses its scalar tests and their centered span.
Its stored Taylor scale can therefore be zero. The point already
contains the transformed noise, and the subsequent test matrix uses the
original nonzero noise scale.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss Table Jet Jet.Action

variable {K Γ k L I α σ : Type} [Field K] [Field k] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation L Γ}
    (r : Data u k)

theorem zero_taylor (p : MvPolynomial I K) : taylor 0 p = C p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [taylor,eval₂Hom_C]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,taylor,eval₂Hom_X',map_zero,map_zero,zero_mul,add_zero]

def pointChart (O : Subring L) (ι : K →+* L) (y : I → L) : Chart I K O where
  ι := ι
  y := y
  s := 0
  stable := by
    classical
    intro p hp d
    rw [zero_taylor,coeff_C]
    split
    · exact hp
    · rw [map_zero]
      exact O.zero_mem

variable [Fintype I] (P : Positions I α) (ρ : α → Option σ) (A : Chart I K u.integer)

def shifted : Chart I K (extVal r σ).integer :=
  pointChart _ ((const σ).comp A.ι) (incl σ ∘ orbit A (P.family ρ K))

theorem shifted_point :
    (shifted r P ρ A).y =
      (P.tr (fill ρ ((extVal r σ).integer.subtype ∘ varInt r σ))).mulVec (const σ ∘ A.y) := by
  change incl σ ∘ orbit A _ = _
  rw [P.orbit_eq,map_vector,Positions.family,P.tr_map,map_fill]
  have he : incl σ ∘ (X : σ → MvPolynomial σ L) =
      (extVal r σ).integer.subtype ∘ varInt r σ :=
    funext fun i => (var_val r σ i).symm
  rw [he]
  rfl

theorem shifted_eval (p : MvPolynomial I K) :
    eval₂Hom (shifted r P ρ A).ι (shifted r P ρ A).y p =
      incl σ (Jet.Action.observation A (P.family ρ K) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂Hom_C,Jet.Action.observation,eval₂Hom_C]
    rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',Jet.Action.observation,eval₂Hom_X']
    rfl

theorem orbit_zero :
    constantCoeff ∘ orbit A (P.family ρ K) = A.y := by
  classical
  rw [P.orbit_eq,map_vector,Positions.family,P.tr_map]
  have he : constantCoeff ∘ fill ρ (X : σ → MvPolynomial σ L) = 0 := by
    funext i
    simp only [Function.comp_apply,fill]
    cases ρ i <;> simp
  have hc : constantCoeff ∘ (C : L →+* MvPolynomial σ L) ∘ A.y = A.y := by
    funext i
    simp
  rw [he,P.tr_zero,hc,Matrix.one_mulVec]

theorem observation_zero (p : MvPolynomial I K) :
    coeff 0 (Jet.Action.observation A (P.family ρ K) p) = eval₂Hom A.ι A.y p := by
  change constantCoeff _ = _
  induction p using MvPolynomial.induction_on with
  | C a => rw [Jet.Action.observation,eval₂Hom_C,RingHom.comp_apply,constantCoeff_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,Jet.Action.observation,eval₂Hom_X',eval₂Hom_X']
    exact congrArg (_ * ·) (congrFun (orbit_zero P ρ A) i)

theorem shifted_integral {M : ℕ} (hs : Stable A (P.family ρ K) M)
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ M) :
    eval₂Hom (shifted r P ρ A).ι (shifted r P ρ A).y p ∈ (extVal r σ).integer ↔
      eval₂Hom A.ι A.y p ∈ u.integer := by
  rw [Valuation.mem_integer_iff,shifted_eval,map_incl,norm_le_iff]
  constructor
  · intro h
    rw [Valuation.mem_integer_iff,← observation_zero P ρ A]
    exact h 0
  · intro h
    exact fun a => hs p ⟨hp,h⟩ a

end WeightedCube.Vars

end

/-!
# Symbolic projections and their scalar specializations

Projection onto the retained labels is a linear operation over any
coefficient ring. Each projected variable, viewed as a polynomial in
the retained labels, has degree at most its original exponent sum.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Table NoiseFree GuardDegree Jet Passage

variable {α σ I E K L : Type} [Field K] [Field L] [Fintype I]
    (P : Positions I α) (ρ : α → Option σ) {n d D : ℕ}

omit [Fintype I] in
theorem mask_degree (A : Type) [CommRing A] [Nontrivial A] (i : I) :
    totalDegree (P.mask ρ A i) ≤ size (P.e i) := by
  rw [Positions.mask,Table.restrict,eval₂Hom_monomial,map_one,one_mul,Finsupp.prod]
  apply (totalDegree_finset_prod _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have hu : totalDegree (fill ρ (X : σ → MvPolynomial σ A) j) ≤ 1 := by
    rw [fill]
    cases ρ j <;> simp
  exact (totalDegree_pow _ _).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (P.e i j) hu)

def shown (x : I → MvPolynomial I K) : Triple E σ I K :=
  C (project (P.mask ρ (MvPolynomial I K)) x)

theorem shown_rect (hn : ∀ i, size (P.e i) ≤ n)
    (x : I → MvPolynomial I K) (hx : ∀ i, totalDegree (x i) ≤ d) :
    Rect n d (shown (E := E) P ρ x) := by
  apply Rect.outer_C
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (mask_degree P ρ _ i).trans (hn i)
  · apply bounded_sum
    intro i
    have hm : GuardDegree.Bounded 0 (P.mask ρ (MvPolynomial I K) i) := by
      intro e
      rw [← P.map_mask ρ (C : K →+* MvPolynomial I K),coeff_map,totalDegree_C]
    simpa only [add_zero] using (bounded_C (hx i)).mul hm

def evaluatePoint (ψ : MvPolynomial I K →+* L) :
    Triple E σ I K →+* MvPolynomial E (MvPolynomial σ L) :=
  MvPolynomial.map (MvPolynomial.map ψ)

theorem shown_map (x : I → MvPolynomial I K) (ψ : MvPolynomial I K →+* L) :
    evaluatePoint ψ (shown (E := E) P ρ x) =
      C (project (P.mask ρ L) (ψ ∘ x)) := by
  rw [evaluatePoint,shown,map_C,project_map,P.map_mask]
  rfl

def ax (K : Type) [Field K] (j : Index I D) (i : I) : K :=
  coeff j.d (X i : MvPolynomial I K)

omit [Fintype I] in
theorem ax_map (ι : K →+* L) (j : Index I D) :
    ι ∘ ax K j = ax L j := by
  funext i
  rw [Function.comp_apply,ax,← coeff_map,map_X]
  rfl

theorem output_eq (a : Index I D → L) :
    output a = ∑ j, a j • ax L j := by
  funext i
  simp only [output,functional,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ax]

theorem generators_eq {J : Type} (O : Subring L) (u : J → I → L) (j : J) :
    generators (P.mask ρ O) u j = project (P.mask ρ L) (u j) := by
  rw [generators,P.map_mask]

end WeightedCube.Probe

end

/-!
# Clearing denominators in the actual generator list

One common determinant clears every projected generator with independent
noise. Its degree in the point is controlled by the adjugate bound, while
the two outer degrees stay bounded by the size of one position or one.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Table NoiseFree Jet Minor GuardDegree Passage

variable {α σ I E T K L : Type} [Field K] [Field L] [Fintype I]
    (P : Positions I α) (ρ : α → Option σ) {n M D : ℕ}
    [DecidableEq (Index I D)] (f : T → MvPolynomial I K) (p : Index I D → T)
    (s : K) (ι : K →+* L) (z : I → L)

def perturb (j : E) : Triple E σ I K := C (C (C s)) * X j

def numer : Option (Index I D) → Triple (Option (Index I D)) σ I K
  | none => C (C (jet f p).det) * (shown P ρ X + perturb s none)
  | some i => C (C (jet f p).det) * perturb s (some i) +
      ∑ j, C (C ((jet f p).adjugate i j)) * shown P ρ (C ∘ ax K j)

omit [Fintype I] [DecidableEq (Index I D)] in
theorem perturb_rect (j : E) : Rect 1 0 (perturb (σ := σ) (I := I) s j) := by
  simpa only [zero_add] using (Rect.both_C (I := I) (σ := σ) (totalDegree_C s).le).mul
    (Rect.variable_bound j)

theorem numer_rect (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hd : ∀ t, (f t).totalDegree ≤ M) (j : Option (Index I D)) :
    Rect n (Fintype.card (Index I D) * (M-1) + 1) (numer P ρ f p s j) := by
  have hc := Rect.both_C (E := Option (Index I D)) (σ := σ) (jet_degree f p hd)
  cases j with
  | none =>
    have hp : Rect n 1 (perturb (E := Option (Index I D)) (I := I) (σ := σ) s none) :=
      (perturb_rect s _).mono hn (Nat.zero_le _)
    have hx := shown_rect (E := Option (Index I D)) (K := K) P ρ he X
      (fun i => (totalDegree_X i).le)
    simpa only [numer,zero_add] using hc.mul (hx.add hp)
  | some i =>
    apply Rect.add
    · simpa only [zero_add] using hc.mul
        ((perturb_rect (I := I) (σ := σ) s (some i)).mono hn (Nat.zero_le 1))
    · apply Rect.sum
      intro j
      have ha := Rect.both_C (E := Option (Index I D)) (σ := σ)
        (adjugate _ (entries f p hd) i j)
      have hx := shown_rect (E := Option (Index I D)) P ρ he (C ∘ ax K j)
        (d := 1) (fun _ => by simp)
      simpa only [zero_add] using ha.mul hx

omit [Fintype I] [DecidableEq (Index I D)] in
theorem perturb_map (j : E) :
    evaluatePoint (eval₂Hom ι z) (perturb (σ := σ) s j) = C (C (ι s)) * X j := by
  rw [evaluatePoint,perturb,map_mul,map_C,map_C,eval₂Hom_C,map_X]

omit [DecidableEq (Index I D)] in
theorem mapped_ax (j : Index I D) :
    evaluatePoint (eval₂Hom ι z) (shown (E := E) P ρ (C ∘ ax K j)) =
      C (project (P.mask ρ L) (ax L j)) := by
  rw [shown_map,← ax_map ι]
  congr 2
  funext i
  exact eval₂Hom_C _ _ _

theorem numer_map {O : Subring L} (h : eval₂Hom ι z (jet f p).det ≠ 0)
    (j : Option (Index I D)) :
    evaluatePoint (eval₂Hom ι z) (numer P ρ f p s j) =
      C (C (eval₂Hom ι z (jet f p).det)) *
        (C (generators (P.mask ρ O) (augmented z (center ι z ∘ f) p) j) + C (C (ι s)) * X j) := by
  have hc (a : MvPolynomial I K) :
      evaluatePoint (E := Option (Index I D)) (σ := σ) (eval₂Hom ι z) (C (C a)) =
        C (C (eval₂Hom ι z a)) := by rw [evaluatePoint,map_C,map_C]
  rw [generators_eq]
  cases j with
  | none =>
    rw [numer,map_mul,hc,map_add,shown_map,perturb_map,augmented]
    have he : eval₂Hom ι z ∘ X = z := funext fun i => eval₂Hom_X' _ _ _
    rw [he]
  | some i =>
    rw [numer,map_add,map_mul,hc,perturb_map,map_sum,augmented,output_eq,
      map_sum,map_sum,mul_add,Finset.mul_sum,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,hc,mapped_ax,clear_inverse _ _ h,jet_map,map_smul,smul_eq_C_mul,
      map_mul,map_mul,map_mul,mul_assoc]

end WeightedCube.Probe

end

/-!
# Homogenized monomial rows at an arbitrary point

The scalar denominator used for clearing is the same even for the
constant monomial. Therefore all full minors have the same correction
factor in the second valuation test.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Table NoiseFree Jet Minor Passage Carrier
open scoped Classical
attribute [local instance] testFinite

variable {α σ I T K L : Type} [Field K] [Field L] [Fintype I]
    (P : Positions I α) (ρ : α → Option σ) {n M D : ℕ}
    [DecidableEq (Index I D)] (f : T → MvPolynomial I K) (p : Index I D → T)
    (s : K) (B : ℕ) (ι : K →+* L) (z : I → L)

abbrev Atom (I : Type) (D : ℕ) := Option (Index I D)

abbrev Tests (I : Type) (D B : ℕ) := ↥(supportSet (Atom I D) B)

def row (j : Tests I D B) : Triple (Atom I D) σ I K :=
  C (C (jet f p).det) ^ (B - size j.val) *
    ∏ i ∈ j.val.support, numer P ρ f p s i ^ j.val i

theorem row_rect (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hd : ∀ t, (f t).totalDegree ≤ M) (j : Tests I D B) :
    Rect (B*n) (B * (Fintype.card (Index I D) * (M-1) + 1)) (row P ρ f p s B j) := by
  have hc := (Rect.both_C (E := Atom I D) (σ := σ) (jet_degree f p hd)).mono
    (Nat.zero_le n) (Nat.le_succ _)
  have h := (hc.pow (B - size j.val)).mul (Rect.product j.val.support j.val _
    (numer_rect P ρ f p s hn he hd))
  have hl : size j.val ≤ B := j.property
  rw [← add_mul,← add_mul] at h
  unfold size at hl h
  rw [Nat.sub_add_cancel hl] at h
  exact h

def actual (O : Subring L) (j : Tests I D B) :=
  Slots.monomials (ι s) (generators (P.mask ρ O) (augmented z (center ι z ∘ f) p)) B j

theorem row_map (O : Subring L) (h : eval₂Hom ι z (jet f p).det ≠ 0)
    (j : Tests I D B) :
    evaluatePoint (eval₂Hom ι z) (row P ρ f p s B j) =
      C (C (eval₂Hom ι z (jet f p).det ^ B)) * actual P ρ f p s B ι z O j := by
  have hc (a : MvPolynomial I K) :
      evaluatePoint (E := Atom I D) (σ := σ) (eval₂Hom ι z) (C (C a)) =
        C (C (eval₂Hom ι z a)) := by rw [evaluatePoint,map_C,map_C]
  rw [row,map_mul,map_pow,hc,map_prod]
  simp only [map_pow,numer_map P ρ f p s ι z (O := O) h,mul_pow]
  have hl : size j.val ≤ B := j.property
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← mul_assoc,← pow_add]
  unfold size at hl ⊢
  rw [Nat.sub_add_cancel hl,actual,Slots.monomials,evaluate,eval₂Hom_monomial,
    map_one,one_mul,Finsupp.prod]

def minor (q : Tests I D B → Slots.Pair σ (Atom I D)) :
    Matrix (Tests I D B) (Tests I D B) (MvPolynomial I K) :=
  Matrix.of fun i j => coeff (q j).2 (coeff (q j).1 (row P ρ f p s B i))

theorem minor_degree (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hd : ∀ t, (f t).totalDegree ≤ M)
    (q : Tests I D B → Slots.Pair σ (Atom I D)) :
    totalDegree (minor P ρ f p s B q).det ≤
      Fintype.card (Tests I D B) * (B * (Fintype.card (Index I D) * (M-1) + 1)) :=
  GuardDegree.determinant _ (fun i j => (row_rect P ρ f p s B hn he hd i).inner
    (q j).1 (q j).2)

theorem minor_eval (O : Subring L) (h : eval₂Hom ι z (jet f p).det ≠ 0)
    (q : Tests I D B → Slots.Pair σ (Atom I D)) :
    eval₂Hom ι z (minor P ρ f p s B q).det =
      eval₂Hom ι z (jet f p).det ^ (B * Fintype.card (Tests I D B)) *
      (Slots.minor (actual P ρ f p s B ι z O) q).det := by
  rw [RingHom.map_det,pow_mul,← Matrix.det_smul]
  congr 1
  ext i j
  change eval₂Hom ι z (coeff (q j).2 (coeff (q j).1 (row P ρ f p s B i))) =
    eval₂Hom ι z (jet f p).det ^ B * coeff (q j).2 (coeff (q j).1 (actual P ρ f p s B ι z O i))
  rw [← coeff_map,← coeff_map,← evaluatePoint,row_map P ρ f p s B ι z O h,
    coeff_C_mul,coeff_C_mul]

end WeightedCube.Probe

end

/-!
# Finite lists of auxiliary scalar tests

Keep the normalized scalar basis, all first minors and the cleared
second minors for the chosen first pivot. Each of the two exponent
blocks can be restricted to degree B times the mask bound. All minors
using a position outside this finite box vanish as polynomials.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Table NoiseFree Jet Minor Passage Carrier
open scoped Classical
attribute [local instance] testFinite

variable {α σ I T K : Type} [Field K] [Fintype I]
    (P : Positions I α) (ρ : α → Option σ) {M D : ℕ}
    [DecidableEq (Index I D)] (f : T → MvPolynomial I K) (p : Index I D → T)
    (s : K) (B n : ℕ)

abbrev Address (σ I : Type) (D B n : ℕ) :=
  ↥(supportSet (Atom I D) (B*n)) × ↥(supportSet σ (B*n))

def pair (a : Address σ I D B n) : Slots.Pair σ (Atom I D) := (a.1.val,a.2.val)

def targets : Set (MvPolynomial I K) :=
  Set.range f ∪ Set.range (fun q : Index I D → T => (jet f q).det) ∪
    Set.range (fun q : Tests I D B → Address σ I D B n =>
      (minor P ρ f p s B (pair B n ∘ q)).det)

theorem frame_mem (t : T) : f t ∈ targets P ρ f p s B n :=
  Or.inl (Or.inl ⟨t,rfl⟩)

theorem first_mem (q : Index I D → T) : (jet f q).det ∈ targets P ρ f p s B n :=
  Or.inl (Or.inr ⟨q,rfl⟩)

theorem second_mem (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hd : ∀ t, (f t).totalDegree ≤ M) (q : Tests I D B → Slots.Pair σ (Atom I D)) :
    (minor P ρ f p s B q).det ∈ targets P ρ f p s B n ∨
      (minor P ρ f p s B q).det = 0 := by
  by_cases h : ∀ j, size (q j).1 ≤ B*n ∧ size (q j).2 ≤ B*n
  · exact Or.inl (Or.inr ⟨fun j => (⟨_,(h j).1⟩,⟨_,(h j).2⟩),rfl⟩)
  · obtain ⟨j,hj⟩ := not_forall.mp h
    right
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    change coeff (q j).2 (coeff (q j).1 (row P ρ f p s B i)) = 0
    by_contra hx
    have h' : coeff (q j).1 (row P ρ f p s B i) ≠ 0 :=
      fun h' => hx (by rw [h',coeff_zero])
    have hb := row_rect P ρ f p s B hn he hd i
    exact hj ⟨(le_totalDegree (mem_support_iff.mpr h')).trans hb.outer,
      (le_totalDegree (mem_support_iff.mpr hx)).trans (hb.middle _)⟩

def degreeBound (J R M B : ℕ) :=
  max (max M (J*(M-1))) (R*(B*(J*(M-1)+1)))

theorem targets_degree (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hd : ∀ t, (f t).totalDegree ≤ M) (a : MvPolynomial I K)
    (ha : a ∈ targets P ρ f p s B n) :
    a.totalDegree ≤ degreeBound (Fintype.card (Index I D)) (Fintype.card (Tests I D B)) M B := by
  rcases ha with ((⟨t,rfl⟩ | ⟨q,rfl⟩) | ⟨q,rfl⟩)
  · exact (hd t).trans (le_max_of_le_left (le_max_left ..))
  · exact (jet_degree f q hd).trans (le_max_of_le_left (le_max_right ..))
  · exact (minor_degree P ρ f p s B hn he hd _).trans (le_max_right ..)

variable [Fintype T] [Fintype σ]

theorem targets_finite : (targets P ρ f p s B n).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

omit [Fintype I] [Fintype σ] [DecidableEq (Index I D)] in
theorem range_bound {X : Type} (g : T → X) : (Set.range g).ncard ≤ Fintype.card T := by
  rw [← Set.image_univ]
  apply (Set.ncard_image_le Set.finite_univ).trans
  simp

def countBound (a J R c : ℕ) := a + a^J + c^R

theorem targets_size :
    (targets P ρ f p s B n).ncard ≤
      countBound (Fintype.card T) (Fintype.card (Index I D)) (Fintype.card (Tests I D B))
        (Fintype.card (Address σ I D B n)) := by
  apply (Set.ncard_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Set.ncard_union_le _ _).trans
    exact Nat.add_le_add (range_bound f) ((range_bound _).trans_eq Fintype.card_fun)
  · exact (range_bound _).trans_eq Fintype.card_fun

end WeightedCube.Probe

end
