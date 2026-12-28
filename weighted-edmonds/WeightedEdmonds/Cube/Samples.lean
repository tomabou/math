import WeightedEdmonds.Cube.Rows

/-!
# Equivalence of the split and ordinary carrier tests

The valuation on a carrier is computed from the ordinary polynomial
in all its displacements plus the noise. Splitting some variables into
a second block gives exactly the expression from the bounded-motion
lemma. The orders are equal, also when one internal variable is erased.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table Minor

variable {Ω L Γ : Type*} [DecidableEq Ω] [Field L] [LinearOrder Γ]
    {O : Subring L} {ν : L → Γ} (A T J R S V : Finset Ω) (n : ℕ)
    (b : Ω → L) (p : MvPolynomial Ω L) (s : L)
    (f : MvPolynomial (Rows A n ⊕ A) L)

/-- Bound on every displacement and noise coefficient. -/
def On (ν : L → Γ) (a : L) : Prop :=
  ∀ d, Lower ν a (coeff d (noisyTest s (samples A R n b p) f))

theorem split_samples (ha : A ⊆ S) (hJ : J ⊆ T) (hV : V ⊆ J) (hS : Disjoint S J) :
    splitVars (label J) ∘ samples A (S ∪ V) n b p =
      formalData (label T) (select T J V) (active S) b p (exponent A n) (Subtype.val : A → Ω) := by
  rw [map_samples,split_point T J S V hJ hV hS]
  have he : (splitVars (label J) : MvPolynomial Ω L →+* MvPolynomial J (MvPolynomial Ω L)).comp C = C.comp C :=
    RingHom.ext (split_C _)
  rw [he]
  funext j
  cases j with
  | inl i =>
    simp only [data,formalData,Sum.elim_inl,observed]
    rw [same_row A S n ha _ _ i,map_map]
  | inr i => simp only [data,formalData,Sum.elim_inr]

theorem split_test (ha : A ⊆ S) (hJ : J ⊆ T) (hV : V ⊆ J) (hS : Disjoint S J) :
    MvPolynomial.map (splitVars (label J)) (noisyTest s (samples A (S ∪ V) n b p) f) =
      noisyTest (C s)
        (formalData (label T) (select T J V) (active S) b p (exponent A n) (Subtype.val : A → Ω))
        (MvPolynomial.map C f) := by
  have h := split_samples A T J S V n b p ha hJ hV hS
  induction f using MvPolynomial.induction_on with
  | C x => simp only [noisyTest,eval₂Hom_C,RingHom.comp_apply,map_C,split_C]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,map_mul,hf,map_X]
    have he := congrFun h i
    rw [Function.comp_apply] at he
    simp only [noisyTest,eval₂Hom_X',map_add,map_mul,map_C,map_X,split_C,he]

theorem on_iff (hν : Compares O.subtype ν) (a : L)
    (ha : A ⊆ S) (hJ : J ⊆ T) (hV : V ⊆ J) (hS : Disjoint S J) :
    On A (S ∪ V) n b p s f ν a ↔
    Holds ν (ν a) (label T) (select T J V) (active S) b p (exponent A n)
      (Subtype.val : A → Ω) s f := by
  unfold On Holds
  rw [← split_test A T J S V n b p s f ha hJ hV hS]
  apply forall_congr'
  intro d
  rw [coeff_map]
  exact split_iff hν a (label J) Subtype.val (fun i j => (label_eq _ i j).mp) _

theorem restrict_point (h : S ⊆ R) :
    Table.restrict (active S) ∘ point (active R) b = point (active S) b := by
  funext i
  have hc : Table.restrict (active S) (C (b i)) = C (b i) := eval₂Hom_C _ _ _
  rw [Function.comp_apply,active_point,active_point,map_add,hc]
  by_cases hi : i ∈ R
  · rw [if_pos hi,keep_X]
  · have hs : i ∉ S := fun hh => hi (h hh)
    rw [if_neg hi,if_neg hs,map_zero]

theorem restrict_samples (h : S ⊆ R) :
    Table.restrict (active S) ∘ samples A R n b p = samples A S n b p := by
  have hc : (Table.restrict (active S) (A := L)).comp C = C := by
    apply RingHom.ext
    intro a
    exact eval₂Hom_C _ _ _
  rw [map_samples,restrict_point R S b h,hc,samples]

theorem restrict_test (h : S ⊆ R) :
    MvPolynomial.map (Table.restrict (active S)) (noisyTest s (samples A R n b p) f) =
      noisyTest s (samples A S n b p) f := by
  have ht := restrict_samples A R S n b p h
  induction f using MvPolynomial.induction_on with
  | C x => simp only [noisyTest,eval₂Hom_C,RingHom.comp_apply,map_C,Table.restrict]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf]
    have he := congrFun ht i
    rw [Function.comp_apply] at he
    have hc : Table.restrict (active S) (C s) = C s := eval₂Hom_C _ _ _
    simp only [noisyTest,eval₂Hom_X',map_add,map_mul,map_C,map_X,hc,he]

theorem restrict_on (hν : Compares O.subtype ν) (a : L) (h : S ⊆ R)
    (ho : On A R n b p s f ν a) : On A S n b p s f ν a := by
  intro d
  rw [← restrict_test A R S n b p s f h,coeff_map]
  apply integral_change hν (ho d) _ (Table.restrict (active S))
    (fun x => eval₂Hom_C _ _ _)
  intro z
  change Table.restrict (active S) (MvPolynomial.map O.subtype z) = _
  induction z using MvPolynomial.induction_on with
  | C x => simp only [Table.restrict,map_C,eval₂Hom_C]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
  | mul_X z i hz =>
    rw [map_mul,map_mul,map_mul,map_mul,hz,map_X,keep_X,keep_X]
    split <;> simp

end WeightedCube.Carrier

end

/-!
# The exact cube implication on finite label sets

The coordinates and all labels in the test are explicit. For each
test of degree at most B the reference lower bound transfers from
the smaller carriers R minus i to R. The interface `Rule` records this
implication on the split polynomial. It is verified from a Gauss readout
and the comparison detector.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table Minor

variable {Ω L Γ : Type*} [DecidableEq Ω] [Field L] [LinearOrder Γ]
    {O : Subring L} {ν : L → Γ} (A T J R : Finset Ω) (n : ℕ)
    (b : Ω → L) (p : MvPolynomial Ω L) (s : L) (B : ℕ)

theorem union_blocks (h : J ⊆ R) : (R \ J) ∪ J = R := by
  ext i
  simp only [Finset.mem_union,Finset.mem_sdiff]
  constructor
  · exact fun h' => h'.elim And.left (@h i)
  · intro hi
    by_cases hj : i ∈ J
    · exact .inr hj
    · exact .inl ⟨hi,hj⟩

theorem union_erase (h : J ⊆ R) (i : J) : (R \ J) ∪ J.erase i.val = R.erase i.val := by
  ext j
  simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_erase]
  constructor
  · rintro (⟨hr,hj⟩|⟨hi,hj⟩)
    · exact ⟨fun e => hj (e.symm ▸ i.property),hr⟩
    · exact ⟨hi,h hj⟩
  · rintro ⟨hi,hr⟩
    by_cases hj : j ∈ J
    · exact .inr ⟨hi,hj⟩
    · exact .inl ⟨hr,hj⟩

def Rule (ν : L → Γ) : Prop :=
  ∀ (a : L) (f : MvPolynomial (Rows A n ⊕ A) L), f.totalDegree ≤ B →
    (∀ i : ↥(T \ A), Holds ν (ν a) (label T)
      (erase (select T (T \ A) (T \ A)) i)
      (active (R \ (T \ A))) b p (exponent A n) (Subtype.val : A → Ω) s f) →
      Holds ν (ν a) (label T) (select T (T \ A) (T \ A))
        (active (R \ (T \ A))) b p (exponent A n) (Subtype.val : A → Ω) s f

theorem carrier_bound (hν : Compares O.subtype ν) (ha : A ⊆ R) (ht : T ⊆ R)
    (hr : Rule A T R n b p s B ν)
    (a : L) (f : MvPolynomial (Rows A n ⊕ A) L) (hf : f.totalDegree ≤ B)
    (hfaces : ∀ i ∈ T \ A, On A (R.erase i) n b p s f ν a) :
    On A R n b p s f ν a := by
  let U := T \ A
  have hU : U ⊆ T := Finset.sdiff_subset
  have hur := hU.trans ht
  have hs : A ⊆ R \ U := fun i hi =>
    Finset.mem_sdiff.mpr ⟨ha hi,fun h => (Finset.mem_sdiff.mp h).2 hi⟩
  have hd : Disjoint (R \ U) U := Finset.disjoint_left.mpr
    (fun _ h h' => (Finset.mem_sdiff.mp h).2 h')
  have he := on_iff A T U (R \ U) U n b p s f hν a hs hU (Finset.Subset.refl _) hd
  rw [union_blocks U R hur] at he
  apply he.mpr
  apply hr a f hf
  intro i
  rw [select_erase]
  have hi := on_iff A T U (R \ U) (U.erase i.val) n b p s f hν a hs hU
    (Finset.erase_subset _ _) hd
  rw [union_erase U R hur i] at hi
  exact hi.mp (hfaces i.val i.property)

variable {K I L₂ F₂ : Type*} [Field K] [Field L₂] [Field F₂] [Fintype I]
    {O₂ : Subring L₂} {ν₂ : L₂ → Γ} {π₂ : O₂ →+* F₂} {M : ℕ}

theorem rule_of_detector (hp : Bounded n p)
    (P : Positions I T) (hP : P.Includes n)
    (Q : Read Ω (MvPolynomial I L) O₂) (V : Read I L O₂)
    (hqv : Q.scalar = V.ψ) (hord : Read.Orders Q.ψ ν₂)
    (hν₂ : Compares O₂.subtype ν₂) (hπ₂ : ∀ x, π₂ x ≠ 0 ↔ IsUnit x)
    (hbase : ν₂ ∘ Q.base = ν) (ι : K →+* L) (s₀ : K)
    (hd : P.Rejects (select T (T \ A) (T \ A))
      (Q.comparison V hqv P (label T) (active (R \ (T \ A))) ι b p s₀)
      π₂ M B (exponent A n)) :
    Rule A T R n b p (ι s₀) B ν := by
  rw [← hbase]
  intro a f hf hfaces
  exact Q.formal_bound V hqv P (label T) (select T (T \ A) (T \ A))
    (active (R \ (T \ A))) ι b p s₀ (exponent A n) Subtype.val hP
    (label_distinct T) (outside_sdiff A T) hp hν₂ hπ₂ hd hord
    (Read.zero_bound hν₂ (Q.base a)) f hf hfaces

end WeightedCube.Carrier

end

/-!
# Packaging the finite chart data

The hypotheses of the comparison theorem are collected in a structure.
No requirement on a requested motion or a witness occurs among its
fields. This makes it possible to use a different certificate for each
choice of table, requested labels, carrier and precision.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table.Positions

open MvPolynomial Minor Lift Jet Jet.Action NoiseFree

variable {α σ I K F₂ L₂ Γ : Type} [Field K] [Field F₂] [Field L₂]
    [Fintype I] [Fintype α] [Fintype σ] [DecidableEq σ] [LinearOrder Γ]
    {O₂ : Subring L₂}

structure Evidence (P : Positions I α) (ρ : α → Option σ) (A₂ : Chart I K O₂)
    (π₂ : O₂ →+* F₂) (ν₂ : L₂ → Γ) (D M B : ℕ) where
  T : Type
  E' : Type
  J : Type
  N : Type
  Ξ : Type
  F : Type
  F' : Type
  L : Type
  L' : Type
  [ft : Fintype T]
  [fj : Fintype J]
  [fn : Fintype N]
  [fξ : Fintype Ξ]
  [decj : DecidableEq J]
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
  S : Finset (σ →₀ ℕ)
  R : ℕ
  u : ℕ
  π : O →+* F
  π' : O' →+* F'
  M₀ : Matrix J (S ⊕ N) L
  R₀ : J → Row σ F N
  M' : Matrix J (S ⊕ N) L'
  R' : J → Row σ F' N
  M₂ : Matrix J (S ⊕ N) L₂
  R₂ : J → Row σ F₂ N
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
  u' : E' → I → L'
  hu' : ∀ j, ∃ c : O', (fun i => u' j i - c.val * A'.y i) ∈ A'.Lambda D M
  hm : Represents O.subtype π M₀ R₀
  hm' : Represents O'.subtype π' M' R'
  U : Slots σ (Option (Index I D)) N
  hc : U.Complete M₀ (G.ι G.s)
      (generators (P.mask ρ O) (augmented G.y f p)) B
  ha : ∀ j, Achievable (G.ι G.s) (generators (P.mask ρ O) (augmented G.y f p)) B
      (NoiseFree.unpack (U.basis L) M₀ j)
  η : N → MvPolynomial E' (MvPolynomial σ O')
  hrow : ∀ j, Achievable (ψ (G.ι G.s)) (generators (P.mask ρ O') u') B
      (NoiseFree.unpack (mapped O'.subtype η) M' j)
  hvals : ∀ q : J → S ⊕ N, ν (cols M₀ q).det = ν' (cols M' q).det
  hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ
  hπ₂ : ∀ x, π₂ x ≠ 0 ↔ IsUnit x
  hν₂ : Compares O₂.subtype ν₂
  hm₂ : Represents O₂.subtype π₂ M₂ R₂
  hmvals : ∀ q : J → S ⊕ N, ν (cols M₀ q).det = ν₂ (cols M₂ q).det
  f₂ : T → MvPolynomial I L₂
  ht : ∀ t, f₂ t ∈ A₂.layer M
  hfvals : ν (cols (coefficients D f) p).det = ν₂ (cols (coefficients D f₂) p).det
  hz : ν 0 = ν₂ 0
  hc₂ : U.Complete M₂ (A₂.ι A₂.s)
      (generators (P.mask ρ O₂) (augmented A₂.y f₂ p)) B

variable {P : Positions I α} {ρ : α → Option σ} {A₂ : Chart I K O₂}
    {π₂ : O₂ →+* F₂} {ν₂ : L₂ → Γ} {D M B : ℕ}

theorem Evidence.rejects {E H : Type} [Fintype E] (d : E → H →₀ ℕ)
    (hd : ∀ e, Passage.size (d e) ≤ D)
    (c : Evidence P ρ A₂ π₂ ν₂ D M B) : P.Rejects ρ A₂ π₂ M B d := by
  obtain @⟨T, E', J, N, Ξ, F, F', L, L', ft, fj, fn, fξ, decj, decd, ff, ff', fl, fl', alg, frac,
    O, O', ν, ν', S, R, u, π, π', M₀, R₀, M', R', M₂, R₂, G, A', hπ, hsurj, hπ',
    hsurj', hν, hν', hn, hM, hmD, hy₀, hs, hv, g, hg, x, hb, hcount, f, hspan, p, hp,
    ψ, κ, hκ, hι, hφ, r, hr, hy, horbit, u', hu', hm, hm', U, hc, ha, η, hrow, hvals,
    hsize, hπ₂, hν₂, hm₂, hmvals, f₂, ht, hfvals, hz, hc₂⟩ := c
  intro h h0 hint a δ he w hw hface
  exact P.comparison_zero ρ G A' hπ hsurj hπ' hsurj' hν hν' hn hM hmD hy₀ hs hv g hg x hb hcount f hspan p
    hp ψ κ hκ hι hφ r hr hy horbit u' hu' hm hm' U hc ha η hrow hvals hsize A₂
    hπ₂ hν₂ hm₂ hmvals f₂ ht hfvals hz hc₂
    h h0 hint d hd a δ he w hw hface

end WeightedCube.Table.Positions

end

/-!
# A local comparison certificate on the actual full boxes

The table on T is the box of individual degree n and the smaller test
uses every coefficient on A plus all raw coordinates on A. The order
required for the bounded motions is n times the cardinality of A.
The independent evaluation variables are included in the certificate.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table Minor

variable {Ω L Γ : Type} [DecidableEq Ω] [Field L] [LinearOrder Γ]

structure Frame (A T R : Finset Ω) (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L)
    (s : L) (B : ℕ) (ν : L → Γ) where
  L₂ : Type
  F₂ : Type
  [fl : Field L₂]
  [ff : Field F₂]
  O₂ : Subring L₂
  ν₂ : L₂ → Γ
  π₂ : O₂ →+* F₂
  Q : Read Ω (MvPolynomial (Rows T n) L) O₂
  V : Read (Rows T n) L O₂
  hqv : Q.scalar = V.ψ
  hord : Read.Orders Q.ψ ν₂
  hbase : ν₂ ∘ Q.base = ν
  D : ℕ
  M : ℕ
  hD : n * A.card ≤ D
  certificate : Positions.Evidence (Positions.box T n) (select T (T \ A) (T \ A))
    (Q.comparison V hqv (Positions.box T n) (label T) (active (R \ (T \ A)))
      (RingHom.id L) b p s) π₂ ν₂ D M B

variable {A T R : Finset Ω} {n : ℕ} {b : Ω → L} {p : MvPolynomial Ω L}
    {s : L} {B : ℕ} {ν : L → Γ}

theorem Frame.rule (c : Frame A T R n b p s B ν) (hp : Bounded n p) :
    Rule A T R n b p s B ν := by
  obtain @⟨L₂,F₂,fl,ff,O₂,ν₂,π₂,Q,V,hqv,hord,hbase,D,M,hD,c⟩ := c
  exact rule_of_detector A T R n b p B hp (Positions.box T n)
    (Positions.box_includes n) Q V hqv hord c.hν₂ c.hπ₂ hbase (RingHom.id L) s
    (c.rejects (exponent A n) (fun e => (exponent_order A n e).trans hD))

theorem Frame.on_full {O : Subring L} (c : Frame A T R n b p s B ν)
    (hp : Bounded n p) (hν : Compares O.subtype ν) (ha : A ⊆ R) (ht : T ⊆ R)
    (a : L) (f : MvPolynomial (Rows A n ⊕ A) L) (hf : f.totalDegree ≤ B)
    (hfaces : ∀ i ∈ T \ A, On A (R.erase i) n b p s f ν a) :
    On A R n b p s f ν a :=
  carrier_bound A T R n b p s B hν ha ht (c.rule hp) a f hf hfaces

end WeightedCube.Carrier

end
