import WeightedEdmonds.Cube.Projection

/-!
# No strict drop from a motion detector

The detector is exactly the conclusion of the comparison argument for
all bounded motions and arbitrary noise-independent witnesses. All
hypotheses of an individual motion are now constructed from the ambient
polynomial and a coefficientwise Gauss evaluation. The only numerical
bound on the requested motion coefficients is their total order.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial NoiseFree Jet Passage

variable {Ω α σ H I E T J K F L Γ : Type*}
    [CommRing J] [Field K] [Field F] [Field L] {O : Subring L}
    [LinearOrder Γ] [Fintype I] [DecidableEq σ] {B M D n : ℕ}

namespace Positions

/-- An implication supplied by the finite comparison certificate. -/
def Rejects (P : Positions I α) (ρ : α → Option σ) (A : Chart I K O)
    (π : O →+* F) (M B : ℕ) (d : E → H →₀ ℕ) : Prop :=
  ∀ h : I → MvPolynomial H L, (∀ i, coeff 0 (h i) = A.y i) →
    (∀ q, A.Test M q → ∀ e, coeff e (eval₂Hom (C.comp A.ι) h q) ∈ O) →
    ∀ (a : E → MvPolynomial σ L) (δ : E → MvPolynomial σ O),
    (∀ e, a e = generators (P.mask ρ O) (fun j i => coeff (d j) (h i)) e +
      C (A.ι A.s) * MvPolynomial.map O.subtype (δ e)) →
    ∀ w : MvPolynomial σ F, Witness π (A.ι A.s) a B w →
      (∀ i, face i w = 0) → w = 0

end Positions

namespace Read

variable (R : Read H J O) (P : Positions I α)
    (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (b : Ω → J) (p : MvPolynomial Ω J) (d : E → H →₀ ℕ) (r : T → Ω)

/-- The smaller observation table at the actual center with independent
free variables already read in the larger field. -/
def values : E ⊕ T → MvPolynomial σ L :=
  dataset τ ρ κ (R.ψ ∘ point κ b) (MvPolynomial.map R.scalar p) d r

variable {π : O →+* F} {ν : L → Γ} {q : Γ}

theorem no_drop
    (hP : P.Includes n) (hτ : Distinct τ) (ho : Outside τ ρ r)
    (hp : Bounded n p) (A : Chart I K O) (ι : K →+* J) (hι : A.ι = R.scalar.comp ι)
    (u : I → J) (hu : ∀ i, R.scalar (u i) ∈ O)
    (hy : A.y = R.ψ ∘ P.motion τ κ b p (ι A.s) u)
    (hν : Minor.Compares O.subtype ν) (hπ : ∀ a, π a ≠ 0 ↔ IsUnit a)
    (hd : P.Rejects ρ A π M B d) (hq : q ≤ ν 0)
    (f : MvPolynomial (E ⊕ T) L) (hf : f.totalDegree ≤ B)
    (hfaces : ∀ i, Above ν q (evaluate (A.ι A.s) (R.values τ (erase ρ i) κ b p d r) f)) :
    Above ν q (evaluate (A.ι A.s) (R.values τ ρ κ b p d r) f) := by
  classical
  by_contra hdrop
  obtain ⟨w,hw,hW,he⟩ := witness_dataset τ ρ κ _ _ d r ho hν hπ hq f hf hdrop hfaces
  let U := fun i => (⟨R.scalar (u i),hu i⟩ : O)
  have hfull := P.bounded_full hP τ hτ κ (R.ψ ∘ point κ b) (hp.map R.scalar)
  apply hw
  refine hd _ (R.at_zero τ κ b p P (ι A.s) u A hy)
    (R.bounded τ κ b p P (ι A.s) u A ι hι hy) _
    (P.correction ρ U d) ?_ w hW he
  intro e
  rw [hι,RingHom.comp_apply]
  exact P.projected_noisy τ ρ κ hfull (R.scalar (ι A.s)) U d e

end Read

end WeightedCube.Table

end

/-!
# Constructing the Gauss hypotheses from coefficientwise orders

The coefficientwise order formula for an evaluation implies both the
integral and the unit tests for the independent-noise chart. This includes
the case of a nonfield coefficient ring consisting of polynomials in
other independent variables. The order formula also commutes with
swapping two independent polynomial blocks.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table.Read

open MvPolynomial Jet Minor

variable {H I J K L Γ : Type*} [CommRing J] [Field K] [Field L] [LinearOrder Γ]
    {O : Subring L} {ν : L → Γ}

def Orders (ψ : MvPolynomial H J →+* L) (ν : L → Γ) : Prop :=
  ∀ p q, q ≤ ν (ψ p) ↔ ∀ d, q ≤ ν (ψ (C (coeff d p)))

theorem integral_iff (hν : Compares O.subtype ν) (x : L) : x ∈ O ↔ ν 1 ≤ ν x := by
  rw [hν]
  constructor
  · intro h
    exact ⟨⟨x,h⟩,(one_mul x).symm⟩
  · rintro ⟨a,ha⟩
    rw [ha,one_mul]
    exact a.2

theorem unit_iff (hν : Compares O.subtype ν) (x : L) : UnitAt O x ↔ ν x = ν 1 := by
  constructor
  · rintro ⟨a,⟨u,rfl⟩,rfl⟩
    apply le_antisymm
    · refine (hν _ _).mpr ⟨↑(u⁻¹),?_⟩
      change (1 : L) = O.subtype u.val * O.subtype (↑(u⁻¹))
      rw [← map_mul,Units.mul_inv,map_one]
    · exact (integral_iff hν _).mp u.val.2
  · intro h
    obtain ⟨a,ha⟩ := (hν 1 x).mp h.ge
    obtain ⟨b,hb⟩ := (hν x 1).mp h.le
    rw [one_mul] at ha
    have he : a * b = 1 := by
      apply O.subtype_injective
      rw [map_mul,← ha,← hb,map_one]
    exact ⟨a,IsUnit.of_mul_eq_one b he,ha⟩

/-- An order-valued polynomial readout supplies the integral readout. -/
def ofOrders (hν : Compares O.subtype ν) (ψ : MvPolynomial H J →+* L)
    (h : Orders ψ ν) : Read H J O where
  ψ := ψ
  gauss := by
    intro p
    simp only [integral_iff hν]
    exact h p _

theorem zero_bound (hν : Compares O.subtype ν) (x : L) : ν x ≤ ν 0 :=
  (hν _ _).mpr ⟨0,by rw [map_zero,mul_zero]⟩

theorem minimum_attained (hν : Compares O.subtype ν) (x : L) (p : MvPolynomial H L)
    (h : ∀ q, q ≤ ν x ↔ ∀ d, q ≤ ν (coeff d p)) :
    ∃ d, ν x = ν (coeff d p) := by
  classical
  have hu := (h (ν x)).mp le_rfl
  by_cases he : p.support.Nonempty
  · obtain ⟨d,hd,hm⟩ := p.support.exists_min_image (fun d => ν (coeff d p)) he
    refine ⟨d,le_antisymm (hu d) ((h _).mpr ?_)⟩
    intro e
    by_cases hh : e ∈ p.support
    · exact hm e hh
    · rw [notMem_support_iff.mp hh]
      exact zero_bound hν _
  · refine ⟨0,le_antisymm (hu 0) ((h _).mpr ?_)⟩
    intro e
    rw [notMem_support_iff.mp (show e ∉ p.support from fun h => he ⟨e,h⟩)]
    exact zero_bound hν _

section Chart

variable (R : Read I J O) (ι : K →+* J) (b : I → J) (s : K)

theorem chart_order (h : Orders R.ψ ν) (p : MvPolynomial I K) (q : Γ) :
    q ≤ ν (eval₂Hom (R.scalar.comp ι) (R.ψ ∘ noisy ι b s) p) ↔
      ∀ d, q ≤ ν (coeff d (noise (R.scalar.comp ι) (R.scalar ∘ b) s p)) := by
  rw [← R.chart_map,← R.read_eval,h]
  simp only [coeff_map]
  rfl

theorem chart_unit (hν : Compares O.subtype ν) (h : Orders R.ψ ν) (p : MvPolynomial I K)
    (hp : eval₂Hom (R.scalar.comp ι) (R.ψ ∘ noisy ι b s) p ∈ O) :
    UnitAt O (eval₂Hom (R.scalar.comp ι) (R.ψ ∘ noisy ι b s) p) ↔
      ∃ d, UnitAt O (coeff d (noise (R.scalar.comp ι) (R.scalar ∘ b) s p)) := by
  have he := R.chart_order ι b s h p
  obtain ⟨d,hd⟩ := minimum_attained hν _ _ he
  simp only [unit_iff hν]
  constructor
  · intro hx
    exact ⟨d,hd.symm.trans hx⟩
  · rintro ⟨e,hh⟩
    have hle := (he _).mp le_rfl e
    exact le_antisymm (hle.trans hh.le) ((integral_iff hν _).mp hp)

def gaussChart (hν : Compares O.subtype ν) (h : Orders R.ψ ν) : Gauss I K O where
  ι := R.scalar.comp ι
  b := R.scalar ∘ b
  y := R.ψ ∘ noisy ι b s
  s := s
  integral := R.chart_integral ι b s
  unit := R.chart_unit ι b s hν h

end Chart

theorem transpose_orders (R : Read H (MvPolynomial I J) O) (N : Read I J O)
    (hn : R.scalar = N.ψ) (hr : Orders R.ψ ν) (hn' : Orders N.ψ ν) :
    Orders (R.transpose N hn).ψ ν := by
  intro p q
  change q ≤ ν (R.ψ (swap p)) ↔ ∀ d, q ≤ ν (R.ψ (swap (C (coeff d p))))
  rw [hr]
  have he (a : MvPolynomial I J) : R.ψ (C a) = N.ψ a := congrArg (fun φ => φ a) hn
  constructor
  · intro h d
    rw [swap_C,hr]
    intro e
    rw [coeff_map,he]
    have ha := h e
    rw [he,hn'] at ha
    simpa only [swap_coeff] using ha d
  · intro h e
    rw [he,hn']
    intro d
    rw [swap_coeff]
    have ha := h d
    rw [swap_C,hr] at ha
    have hh := ha e
    rw [coeff_map,he] at hh
    exact hh

end WeightedCube.Table.Read

end

/-!
# Face domination on the concrete free-variable chart

The smaller observations here contain no chart-noise indeterminates.
The comparison chart, used only for its finite dual data, is constructed
with independent noise in every table coordinate. No motion or witness
is given as input to the face-domination theorem.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table.Read

open MvPolynomial NoiseFree Jet Minor

variable {Ω α σ H I E T J K F L Γ : Type*} [CommRing J] [Field K] [Field F]
    [Field L] [LinearOrder Γ] {O : Subring L}
    (R : Read H (MvPolynomial I J) O) (N : Read I J O) (hn : R.scalar = N.ψ)
    (P : Positions I α) (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (ι : K →+* J) (b : Ω → J) (p : MvPolynomial Ω J) (s : K)
    (d : E → H →₀ ℕ) (r : T → Ω)

/-- Read just the free variables, without any use of the noise variables. -/
def free : MvPolynomial H J →+* L := R.ψ.comp (MvPolynomial.map C)

/-- The scalar embedding on the noiseless part of the coefficient ring. -/
def base : J →+* L := R.scalar.comp C

/-- The raw table at the free center, with just the internal displacements
left as polynomial variables. -/
def exposed : E ⊕ T → MvPolynomial σ L :=
  dataset τ ρ κ (R.free ∘ point κ b) (MvPolynomial.map R.base p) d r

theorem values_exposed : R.values τ ρ κ (C ∘ b) (MvPolynomial.map C p) d r =
    R.exposed τ ρ κ b p d r := by
  have he : R.ψ ∘ point κ (C ∘ b) = R.free ∘ point κ b := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,free,RingHom.comp_apply,map_point]
  rw [values,he,map_map]
  rfl

theorem comparison_scale :
    (R.comparison N hn P τ κ ι b p s).ι (R.comparison N hn P τ κ ι b p s).s =
      R.base (ι s) := by
  rw [R.comparison_scalar]
  rfl

variable [Fintype I] [DecidableEq σ] {π : O →+* F} {ν : L → Γ}
    {q : Γ} {B M n : ℕ}

theorem exposed_bound
    (hP : P.Includes n) (hτ : Distinct τ) (ho : Outside τ ρ r) (hp : Bounded n p)
    (hν : Compares O.subtype ν) (hπ : ∀ a, π a ≠ 0 ↔ IsUnit a)
    (hd : P.Rejects ρ (R.comparison N hn P τ κ ι b p s) π M B d)
    (hq : q ≤ ν 0) (f : MvPolynomial (E ⊕ T) L) (hf : f.totalDegree ≤ B)
    (hfaces : ∀ i, Above ν q (evaluate (R.base (ι s))
      (R.exposed τ (erase ρ i) κ b p d r) f)) :
    Above ν q (evaluate (R.base (ι s)) (R.exposed τ ρ κ b p d r) f) := by
  have hu (i : I) : R.scalar (X i) ∈ O := by
    rw [hn]
    exact N.variable_integral i
  have h := R.no_drop P τ ρ κ (C ∘ b) (MvPolynomial.map C p) d r hP hτ ho
    (hp.map C) (R.comparison N hn P τ κ ι b p s) (C.comp ι)
    (R.comparison_scalar N hn P τ κ ι b p s) X hu
    (R.comparison_y N hn P τ κ ι b p s) hν hπ hd hq f hf
  simp only [R.values_exposed,R.comparison_scale] at h
  exact h hfaces

end WeightedCube.Table.Read

end

/-!
# All free, internal and noise variables kept polynomial

The chart bound can be stated on the exact three-block expansion of a
scalar test, before the Gauss field is introduced. The relevant order of
a scalar coefficient is its original order transported by the base map.
Every assertion on a coordinate face is a specialization of this same
polynomial formula.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial NoiseFree Minor

variable {Ω α σ H I E T A A' J K L F Γ : Type*} [CommRing A] [CommRing A']
    [CommRing J] [Field K] [Field L] [Field F] [LinearOrder Γ] {O : Subring L}

theorem map_internal (φ : A →+* A') (τ : Ω → Option α) (ρ : α → Option σ) (b : Ω → A) :
    MvPolynomial.map φ ∘ internal τ ρ b = internal τ ρ (φ ∘ b) := by
  have h : MvPolynomial.map φ ∘ X = (X : σ → MvPolynomial σ A') := funext (map_X _)
  have he : MvPolynomial.map φ ∘ fill τ (fill ρ X) = fill τ (fill ρ X) := by
    rw [map_fill,map_fill,h]
  funext i
  rw [Function.comp_apply,internal,map_add,map_C,internal,Function.comp_apply,
    show MvPolynomial.map φ (fill τ (fill ρ X) i) = _ from congrFun he i]

theorem map_observed (φ : A →+* A') (τ : Ω → Option α) (ρ : α → Option σ)
    (κ : Ω → Option H) (b : Ω → A) (p : MvPolynomial Ω A) (d : E → H →₀ ℕ) :
    MvPolynomial.map φ ∘ observed τ ρ κ b p d =
      observed τ ρ κ (φ ∘ b) (MvPolynomial.map φ p) d := by
  have hc : (MvPolynomial.map (σ := σ) φ).comp C = C.comp φ := by
    apply RingHom.ext
    intro a
    exact map_C _ _
  funext e
  rw [Function.comp_apply,observed,← coeff_map,map_localize,map_internal,map_map,hc,
    observed,map_map]

/-- Form the formal noisy expression over a coefficient ring. -/
def noisyTest (s : A) (g : E → MvPolynomial σ A) :
    MvPolynomial E A →+* MvPolynomial E (MvPolynomial σ A) :=
  eval₂Hom (C.comp C) (fun i => C (g i) + C (C s) * X i)

theorem map_noisyTest (φ : A →+* A') (s : A) (g : E → MvPolynomial σ A)
    (p : MvPolynomial E A) :
    MvPolynomial.map (MvPolynomial.map φ) (noisyTest s g p) =
      noisyTest (φ s) (MvPolynomial.map φ ∘ g) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [noisyTest,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [noisyTest,eval₂Hom_X',map_add,map_C,map_mul,map_X,Function.comp_apply]

/-- Dataset over the coefficient ring of free variables. -/
def formalData (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (b : Ω → J) (p : MvPolynomial Ω J) (d : E → H →₀ ℕ) (r : T → Ω) :
    E ⊕ T → MvPolynomial σ (MvPolynomial H J) :=
  Sum.elim (observed τ ρ κ (point κ b) (MvPolynomial.map C p) d)
    (internal τ ρ (point κ b) ∘ r)

/-- A literal coefficientwise order inequality. The exponents a, c and
e index the added noise, the internal variables and the remaining free
variables respectively. -/
def Holds (ω : J → Γ) (q : Γ) (τ : Ω → Option α) (ρ : α → Option σ)
    (κ : Ω → Option H) (b : Ω → J) (p : MvPolynomial Ω J) (d : E → H →₀ ℕ)
    (r : T → Ω) (s : J) (f : MvPolynomial (E ⊕ T) J) : Prop :=
  ∀ a c e, q ≤ ω (coeff e (coeff c (coeff a
    (noisyTest (C s) (formalData τ ρ κ b p d r) (MvPolynomial.map C f)))))

namespace Read

variable (R : Read H (MvPolynomial I J) O) (N : Read I J O) (hn : R.scalar = N.ψ)
    (P : Positions I α) (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (ι : K →+* J) (b : Ω → J) (p : MvPolynomial Ω J) (s : K)
    (d : E → H →₀ ℕ) (r : T → Ω)

theorem free_C (x : J) : R.free (C x) = R.base x := by
  rw [free,RingHom.comp_apply,map_C]
  rfl

theorem exposed_eq :
    MvPolynomial.map R.free ∘ formalData τ ρ κ b p d r = R.exposed τ ρ κ b p d r := by
  have hc : R.free.comp C = R.base := RingHom.ext R.free_C
  funext j
  cases j with
  | inl e =>
    have he := map_observed R.free τ ρ κ (point κ b) (MvPolynomial.map C p) d
    rw [map_map,hc] at he
    exact congrFun he e
  | inr t => exact congrFun (map_internal R.free τ ρ (point κ b)) (r t)

theorem exposed_test (s₀ : J) (f : MvPolynomial (E ⊕ T) J) :
    MvPolynomial.map (MvPolynomial.map R.free)
      (noisyTest (C s₀) (formalData τ ρ κ b p d r) (MvPolynomial.map C f)) =
        evaluate (R.base s₀) (R.exposed τ ρ κ b p d r) (MvPolynomial.map R.base f) := by
  have hc : R.free.comp C = R.base := RingHom.ext R.free_C
  rw [map_noisyTest,R.exposed_eq,R.free_C,map_map,hc]
  rfl

theorem free_order {ν : L → Γ} (hr : Orders R.ψ ν) (q : Γ) (z : MvPolynomial H J) :
    q ≤ ν (R.free z) ↔ ∀ e, q ≤ ν (R.base (coeff e z)) := by
  rw [free,RingHom.comp_apply,hr]
  simp only [coeff_map]
  rfl

theorem holds_iff {ν : L → Γ} (hr : Orders R.ψ ν) (q : Γ) (s₀ : J)
    (f : MvPolynomial (E ⊕ T) J) :
    Holds (ν ∘ R.base) q τ ρ κ b p d r s₀ f ↔
      Above ν q (evaluate (R.base s₀) (R.exposed τ ρ κ b p d r) (MvPolynomial.map R.base f)) := by
  rw [← R.exposed_test]
  unfold Holds Above
  simp only [coeff_map,R.free_order hr,Function.comp_apply]

variable [Fintype I] [DecidableEq σ] {π : O →+* F} {ν : L → Γ}
    {B M n : ℕ} {q : Γ}

theorem formal_bound
    (hP : P.Includes n) (hτ : Distinct τ) (ho : Outside τ ρ r) (hp : Bounded n p)
    (hν : Compares O.subtype ν) (hπ : ∀ a, π a ≠ 0 ↔ IsUnit a)
    (hd : P.Rejects ρ (R.comparison N hn P τ κ ι b p s) π M B d)
    (hr : Orders R.ψ ν) (hq : q ≤ ν 0)
    (f : MvPolynomial (E ⊕ T) J) (hf : f.totalDegree ≤ B)
    (hfaces : ∀ i, Holds (ν ∘ R.base) q τ (erase ρ i) κ b p d r (ι s) f) :
    Holds (ν ∘ R.base) q τ ρ κ b p d r (ι s) f := by
  apply (R.holds_iff τ ρ κ b p d r hr q _ _).mpr
  apply R.exposed_bound N hn P τ ρ κ ι b p s d r hP hτ ho hp hν hπ hd hq
  · apply le_trans _ hf
    exact Finset.sup_mono (support_map_subset _ _)
  · intro i
    exact (R.holds_iff τ (erase ρ i) κ b p d r hr q _ _).mp (hfaces i)

end Read

end WeightedCube.Table

end

/-!
# Splitting a polynomial order bound by an integral factor

A threshold attained by a scalar, including the order of zero, can be
factored out of a whole polynomial. This characterization also works
for two variable blocks. It gives a direct way to prove that a homomorphism
defined integrally cannot lower an order bound.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Minor

variable {I J A L Γ : Type*} [Field L] [LinearOrder Γ] {O : Subring L} {ν : L → Γ}

def Lower (ν : L → Γ) (a : L) (p : MvPolynomial I L) : Prop :=
  ∀ e, ν a ≤ ν (coeff e p)

def Lower₂ (ν : L → Γ) (a : L) (p : MvPolynomial I (MvPolynomial J L)) : Prop :=
  ∀ e d, ν a ≤ ν (coeff d (coeff e p))

theorem factor (hν : Compares O.subtype ν) (a : L) (p : MvPolynomial I L) :
    Lower ν a p ↔ ∃ P : MvPolynomial I O, p = C a * MvPolynomial.map O.subtype P := by
  classical
  constructor
  · intro h
    choose c hc using fun e => (hν a (coeff e p)).mp (h e)
    let P : MvPolynomial I O := ∑ e ∈ p.support, monomial e (c e)
    refine ⟨P,?_⟩
    conv_lhs => rw [p.as_sum]
    unfold P
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_monomial,C_mul_monomial,hc]
  · rintro ⟨P,rfl⟩
    intro e
    rw [coeff_C_mul,coeff_map]
    exact (hν _ _).mpr ⟨_,rfl⟩

theorem factor₂ (hν : Compares O.subtype ν) (a : L)
    (p : MvPolynomial I (MvPolynomial J L)) :
    Lower₂ ν a p ↔ ∃ P : MvPolynomial I (MvPolynomial J O),
      p = C (C a) * MvPolynomial.map (MvPolynomial.map O.subtype) P := by
  classical
  constructor
  · intro h
    choose c hc using fun e => (factor hν a (coeff e p)).mp (h e)
    refine ⟨∑ e ∈ p.support, monomial e (c e),?_⟩
    conv_lhs => rw [p.as_sum]
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_monomial,C_mul_monomial,hc]
  · rintro ⟨P,rfl⟩
    intro e d
    rw [coeff_C_mul,coeff_map,coeff_C_mul,coeff_map]
    exact (hν _ _).mpr ⟨_,rfl⟩

theorem integral_change (hν : Compares O.subtype ν)
    {a : L} {p : MvPolynomial I L} (h : Lower ν a p)
    (φ : MvPolynomial I L →+* MvPolynomial J L)
    (φ₀ : MvPolynomial I O →+* MvPolynomial J O)
    (hc : ∀ x, φ (C x) = C x)
    (he : ∀ q, φ (MvPolynomial.map O.subtype q) = MvPolynomial.map O.subtype (φ₀ q)) :
    Lower ν a (φ p) := by
  obtain ⟨P,rfl⟩ := (factor hν a p).mp h
  apply (factor hν a _).mpr
  exact ⟨φ₀ P,by rw [map_mul,hc,he]⟩

end WeightedCube.Carrier

end

/-!
# A change of polynomial variable blocks preserves the Gauss bound

Move the variables indexed by a partial labeling to an outer
polynomial ring. A left inverse exists when no two moved variables
share a label. Both substitutions are defined integrally.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Minor

variable {Ω σ A B L Γ : Type*} [CommRing A] [CommRing B] [Field L] [LinearOrder Γ]
    {O : Subring L} {ν : L → Γ}

def splitAtom (β : Ω → Option σ) (i : Ω) : MvPolynomial σ (MvPolynomial Ω A) :=
  match β i with
  | none => C (X i)
  | some j => X j

def splitVars (β : Ω → Option σ) :
    MvPolynomial Ω A →+* MvPolynomial σ (MvPolynomial Ω A) :=
  eval₂Hom (C.comp C) (splitAtom β)

def mergeVars (γ : σ → Ω) :
    MvPolynomial σ (MvPolynomial Ω A) →+* MvPolynomial Ω A :=
  eval₂Hom (RingHom.id _) (X ∘ γ)

theorem split_C (β : Ω → Option σ) (x : A) : splitVars β (C x) = C (C x) :=
  eval₂Hom_C _ _ _

theorem merge_C (γ : σ → Ω) (x : MvPolynomial Ω A) : mergeVars γ (C x) = x :=
  eval₂Hom_C _ _ _

theorem split_map (φ : A →+* B) (β : Ω → Option σ) (p : MvPolynomial Ω A) :
    splitVars β (MvPolynomial.map φ p) =
      MvPolynomial.map (MvPolynomial.map φ) (splitVars β p) := by
  induction p using MvPolynomial.induction_on with
  | C x => rw [map_C,split_C,split_C,map_C,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    simp only [splitVars,eval₂Hom_X',splitAtom]
    cases β i <;> simp

theorem merge_map (φ : A →+* B) (γ : σ → Ω) (p : MvPolynomial σ (MvPolynomial Ω A)) :
    mergeVars γ (MvPolynomial.map (MvPolynomial.map φ) p) =
      MvPolynomial.map φ (mergeVars γ p) := by
  induction p using MvPolynomial.induction_on with
  | C x => rw [map_C,merge_C,merge_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    simp only [mergeVars,eval₂Hom_X',Function.comp_apply,map_X]

theorem undo (β : Ω → Option σ) (γ : σ → Ω)
    (h : ∀ i j, β i = some j → γ j = i) (p : MvPolynomial Ω A) :
    mergeVars γ (splitVars β p) = p := by
  induction p using MvPolynomial.induction_on with
  | C x => rw [split_C,merge_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp]
    have hx : splitVars β (X i : MvPolynomial Ω A) = splitAtom β i := eval₂Hom_X' _ _ _
    rw [hx,splitAtom]
    cases he : β i with
    | none => exact congrArg (p * ·) (merge_C _ _)
    | some j => simp [mergeVars,h i j he]

theorem split_iff (hν : Compares O.subtype ν) (a : L) (β : Ω → Option σ) (γ : σ → Ω)
    (h : ∀ i j, β i = some j → γ j = i) (p : MvPolynomial Ω L) :
    Lower ν a p ↔ Lower₂ ν a (splitVars β p) := by
  rw [factor hν,factor₂ hν]
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨splitVars β P,by rw [map_mul,split_C,split_map]⟩
  · rintro ⟨P,hP⟩
    refine ⟨mergeVars γ P,?_⟩
    conv_lhs => rw [← undo β γ h p,hP,map_mul,merge_C,merge_map]

end WeightedCube.Carrier

end

/-!
# The free carrier and its internal labels

Let T be the large table, A the requested labels, and J the labels of
T outside A. The common free part R minus J remains fixed, while any
subset V of J may be made internal. Erasing one label in the resulting
mask is exactly erasing it in V.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table

variable {Ω L : Type*} [DecidableEq Ω] [CommRing L]
    (A T J S V : Finset Ω)

def active (i : Ω) : Option Ω := if i ∈ A then some i else none

def label (i : Ω) : Option A := if h : i ∈ A then some ⟨i,h⟩ else none

def select (j : T) : Option J := if j.val ∈ V then label J j.val else none

theorem label_of_mem {i : Ω} (hi : i ∈ A) : label A i = some ⟨i,hi⟩ := by
  simp [label,hi]

theorem label_eq (i : Ω) (j : A) : label A i = some j ↔ j.val = i := by
  by_cases h : i ∈ A
  · rw [label_of_mem A h,Option.some_inj,Subtype.ext_iff,eq_comm]
  · have he : j.val ≠ i := fun e => h (e ▸ j.property)
    simp [label,h,he]

theorem label_distinct : Distinct (label T) := by
  intro i j a hi hj
  exact ((label_eq _ _ _).mp hi).symm.trans ((label_eq _ _ _).mp hj)

theorem active_distinct : Distinct (active T) := by
  intro i j a hi hj
  unfold active at hi hj
  split at hi <;> split at hj <;> simp_all

theorem select_erase (i : J) : erase (select T J J) i = select T J (J.erase i.val) := by
  funext j
  by_cases hj : j.val ∈ J
  · by_cases he : j.val = i.val
    · simp [erase,select,he,label_of_mem J i.property]
    · have hn : label J j.val ≠ some i := fun h => he ((label_eq J _ i).mp h).symm
      simp [erase,select,hj,hn,he]
  · simp [erase,select,hj]

theorem outside_sdiff : Outside (label T) (select T (T \ A) (T \ A)) (Subtype.val : A → Ω) := by
  intro t
  by_cases h : t.val ∈ T
  · rw [label_of_mem _ h]
    simp [select,t.property]
  · simp [label,h]

theorem active_point (b : Ω → L) (i : Ω) :
    point (active A) b i = C (b i) + if i ∈ A then X i else 0 := by
  by_cases h : i ∈ A <;> simp [point,fill,active,h]

theorem split_point (hJ : J ⊆ T) (hV : V ⊆ J) (hS : Disjoint S J) (b : Ω → L) :
    splitVars (label J) ∘ point (active (S ∪ V)) b =
      internal (label T) (select T J V) (point (active S) b) := by
  funext i
  rw [Function.comp_apply,active_point,map_add,split_C,internal,active_point]
  by_cases hi : i ∈ V
  · have hj := hV hi
    have ht := hJ hj
    have hs : i ∉ S := fun h => Finset.disjoint_left.mp hS h hj
    have hx : splitVars (label J) (X i : MvPolynomial Ω L) = X (⟨i,hj⟩ : J) := by
      rw [splitVars,eval₂Hom_X',splitAtom,label_of_mem _ hj]
    simp [hi,hs,fill,select,label_of_mem _ hj,label_of_mem _ ht,hx]
  · have hz : fill (label T) (fill (select T J V) X) i = (0 : MvPolynomial J (MvPolynomial Ω L)) := by
      by_cases ht : i ∈ T
      · simp [fill,label_of_mem T ht,select,hi]
      · simp [fill,label,ht]
    rw [hz,add_zero]
    by_cases h : i ∈ S
    · have hj := fun h' => Finset.disjoint_left.mp hS h h'
      have hx : splitVars (label J) (X i : MvPolynomial Ω L) = C (X i) := by
        rw [splitVars,eval₂Hom_X',splitAtom,label,dif_neg hj]
      simp [h,hx]
    · simp [h,hi]

end WeightedCube.Carrier

end

/-!
# The requested table and its raw entries on a carrier

The coefficient index is the full bounded box on the requested set A.
Extending its exponent by zero identifies that same coefficient in a
larger local expansion. Setting additional displacement variables to
zero therefore leaves every requested row unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table Jet Passage

variable {Ω L L' : Type*} [DecidableEq Ω] [CommRing L] [CommRing L']
    (A R S : Finset Ω) (n : ℕ)

abbrev Rows := Positions.Box A n

def exponent (i : Rows A n) : Ω →₀ ℕ :=
  ((Positions.box A n).e i).mapDomain (Subtype.val : A → Ω)

omit [DecidableEq Ω] in
theorem exponent_order (i : Rows A n) : size (exponent A n i) ≤ n * A.card := by
  rw [exponent,size_map,← Fintype.card_coe]
  exact Positions.box_order _ i

omit [DecidableEq Ω] in
theorem exponent_support (i : Rows A n) (j : Ω) (hj : j ∉ A) :
    exponent A n i j = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨k,rfl⟩
  exact hj k.property

theorem keep_X (j : Ω) :
    Table.restrict (active A) (X j : MvPolynomial Ω L) = if j ∈ A then X j else 0 := by
  by_cases h : j ∈ A <;> simp [Table.restrict,fill,active,h]

theorem keep_coeff (p : MvPolynomial Ω L) (d : Ω →₀ ℕ)
    (hd : ∀ i ∉ A, d i = 0) :
    coeff d (Table.restrict (active A) p) = coeff d p := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C x => rw [Table.restrict,eval₂Hom_C]
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp _ hd,hq _ hd]
  | mul_X p j hp =>
    rw [map_mul,keep_X]
    split
    · rw [coeff_mul_X',coeff_mul_X']
      split
      · exact hp _ (fun i hi => by simp [hd i hi])
      · rfl
    · next h =>
        rw [mul_zero,coeff_zero,coeff_mul_X',if_neg (by simpa using hd j h)]

theorem keep_localize (ha : A ⊆ S) (b : Ω → L) (p : MvPolynomial Ω L) :
    Table.restrict (active A) (localize (active S) b p) = localize (active A) b p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp only [Table.restrict,localize,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp only [localize,eval₂Hom_X',active_point,map_add]
    by_cases hi : i ∈ A
    · rw [if_pos (ha hi),if_pos hi,keep_X,if_pos hi,Table.restrict,eval₂Hom_C]
    · by_cases h : i ∈ S
      · rw [if_pos h,if_neg hi,keep_X,if_neg hi,Table.restrict,eval₂Hom_C]
      · rw [if_neg h,if_neg hi,map_zero,Table.restrict,eval₂Hom_C]

theorem same_row (ha : A ⊆ S) (b : Ω → L) (p : MvPolynomial Ω L) (i : Rows A n) :
    coeff (exponent A n i) (localize (active A) b p) =
      coeff (exponent A n i) (localize (active S) b p) := by
  rw [← keep_localize A S ha,keep_coeff _ _ _ (exponent_support A n i)]

/-- The observations as functions of a generic ambient center. -/
def data (b : Ω → L) (p : MvPolynomial Ω L) : Rows A n ⊕ A → L :=
  Sum.elim (fun i => coeff (exponent A n i) (localize (active A) b p)) (b ∘ Subtype.val)

theorem map_data (φ : L →+* L') (b : Ω → L) (p : MvPolynomial Ω L) :
    φ ∘ data A n b p = data A n (φ ∘ b) (MvPolynomial.map φ p) := by
  funext j
  cases j with
  | inl i => simp only [data,Function.comp_apply,Sum.elim_inl,← coeff_map,map_localize]
  | inr i => rfl

/-- The observations on a carrier R, with no assumption that A is
contained in R. -/
def samples (b : Ω → L) (p : MvPolynomial Ω L) : Rows A n ⊕ A → MvPolynomial Ω L :=
  data A n (point (active R) b) (MvPolynomial.map C p)

theorem map_samples (φ : MvPolynomial Ω L →+* L') (b : Ω → L) (p : MvPolynomial Ω L) :
    φ ∘ samples A R n b p =
      data A n (φ ∘ point (active R) b) (MvPolynomial.map (φ.comp C) p) := by
  rw [samples,map_data,map_map]

end WeightedCube.Carrier

end
