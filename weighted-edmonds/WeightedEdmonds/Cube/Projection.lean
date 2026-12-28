import WeightedEdmonds.Cube.Hasse

/-!
# Two sets of displacement variables for a single ambient polynomial

A selected set of labels is specified by a map into an option type.
The operation `localize` adds the chosen displacement to a center.
The joint table first moves the free labels, then records the
coefficients of the table labels. Restriction to internal variables,
followed by swapping the two polynomial variable sets, gives the
ordinary local table at the displaced center. The proof is a formal
identity and holds in every characteristic.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial

variable {Ω α σ H A A' : Type*} [CommRing A] [CommRing A']

/-- Center b with the selected variables added. -/
def point (κ : Ω → Option H) (b : Ω → A) (i : Ω) : MvPolynomial H A :=
  C (b i) + fill κ X i

/-- The ambient polynomial on a displacement chart. -/
def localize (κ : Ω → Option H) (b : Ω → A) :
    MvPolynomial Ω A →+* MvPolynomial H A := eval₂Hom C (point κ b)

/-- The point obtained after moving just the selected internal labels. -/
def internal (τ : Ω → Option α) (ρ : α → Option σ) (b : Ω → A) (i : Ω) :
    MvPolynomial σ A := C (b i) + fill τ (fill ρ X) i

/-- A polynomial in the table displacement whose coefficients are
polynomials in the motion displacement. -/
def joint (τ : Ω → Option α) (κ : Ω → Option H) (b : Ω → A) :
    MvPolynomial Ω A →+* MvPolynomial α (MvPolynomial H A) :=
  (localize τ (point κ b)).comp (MvPolynomial.map C)

/-- Exchange the coefficient and polynomial variable blocks. -/
def swap : MvPolynomial σ (MvPolynomial H A) →+* MvPolynomial H (MvPolynomial σ A) :=
  eval₂Hom (MvPolynomial.map C) (C ∘ X)

theorem swap_C (r : MvPolynomial H A) :
    swap (C r : MvPolynomial σ (MvPolynomial H A)) = MvPolynomial.map C r :=
  eval₂Hom_C _ _ _

theorem swap_outer (p : MvPolynomial σ A) :
    swap (MvPolynomial.map (C : A →+* MvPolynomial H A) p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C,swap_C,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,map_X,swap,eval₂Hom_X',Function.comp_apply]

theorem map_point (φ : A →+* A') (κ : Ω → Option H) (b : Ω → A) (i : Ω) :
    MvPolynomial.map φ (point κ b i) = point κ (φ ∘ b) i := by
  simp only [point,fill,map_add,map_C,Function.comp_apply]
  cases κ i <;> simp

theorem map_localize (φ : A →+* A') (κ : Ω → Option H) (b : Ω → A)
    (p : MvPolynomial Ω A) :
    MvPolynomial.map φ (localize κ b p) = localize κ (φ ∘ b) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [localize,eval₂Hom_C,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    simp only [localize,eval₂Hom_X',map_point]

theorem switch_atom (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (b : Ω → A) (i : Ω) :
    swap (restrict ρ (joint τ κ b (X i))) =
      localize κ (internal τ ρ b) (MvPolynomial.map C (X i)) := by
  simp only [joint,RingHom.comp_apply,map_X,localize,eval₂Hom_X',point,fill,
    internal,restrict,map_add,eval₂Hom_C]
  cases κ i <;> cases ht : τ i <;>
    simp [swap]
  all_goals rename_i j
  all_goals cases hρ : ρ j <;> simp [fill,hρ] <;> abel

theorem switch (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (b : Ω → A) (p : MvPolynomial Ω A) :
    swap (restrict ρ (joint τ κ b p)) =
      localize κ (internal τ ρ b) (MvPolynomial.map C p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [joint,RingHom.comp_apply,map_C,localize,eval₂Hom_C,restrict,swap_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,map_mul,map_mul,hp,switch_atom]

end WeightedCube.Table

end

/-!
# Recovering every requested row by projecting a motion coefficient

The mask keeps just the internal displacement labels. For a table
covering the joint support, this masked projection of each motion
coefficient is the corresponding row of the smaller table at the
internally displaced point. Independent chart noise changes only the
motion coefficient of degree zero, by an explicitly integral error
times the noise scale.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial NoiseFree

variable {Ω α σ H I E A L : Type*} [CommRing A] [Field L] {O : Subring L}

/-- Requested rows at the displaced center. -/
def observed (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (b : Ω → A) (p : MvPolynomial Ω A) (d : E → H →₀ ℕ) (e : E) : MvPolynomial σ A :=
  coeff (d e) (localize κ (internal τ ρ b) (MvPolynomial.map C p))

namespace Positions

variable (P : Positions I α) (τ : Ω → Option α) (ρ : α → Option σ) (κ : Ω → Option H)
    (b : Ω → A) (p : MvPolynomial Ω A)

/-- All joint displacement monomials on the table labels are retained. -/
def Full : Prop := ∀ a ∈ (joint τ κ b p).support, ∃ i, P.e i = a

/-- The chart table at the moving point, with a fixed vector of noise. -/
def motion (s : A) (u : I → A) (i : I) : MvPolynomial H A :=
  coeff (P.e i) (joint τ κ b p) + C (s * u i)

theorem swap_mask (i : I) :
    swap (P.mask ρ (MvPolynomial H A) i) = C (P.mask ρ A i) := by
  have h := congrFun (P.map_mask ρ (C : A →+* MvPolynomial H A)) i
  rw [← h,swap_outer]

variable [Fintype I]

theorem swap_project (x : I → MvPolynomial H A) (a : H →₀ ℕ) :
    coeff a (swap (project (P.mask ρ (MvPolynomial H A)) x)) =
      project (P.mask ρ A) (fun i => coeff a (x i)) := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,coeff_sum,
    swap_C,P.swap_mask]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm _ (C _),coeff_C_mul,coeff_map,mul_comm]

theorem projected_coeff (hf : P.Full τ κ b p) (d : E → H →₀ ℕ) (e : E) :
    observed τ ρ κ b p d e =
      project (P.mask ρ A) (fun i => coeff (d e) (coeff (P.e i) (joint τ κ b p))) := by
  rw [observed,← switch,← P.swap_project,P.project_eq,P.encode_of_support _ hf]

variable {b : Ω → L} {p : MvPolynomial Ω L}

/-- The only correction is at the motion exponent zero. -/
def correction [DecidableEq H] (u : I → O) (d : E → H →₀ ℕ) (e : E) :
    MvPolynomial σ O := if d e = 0 then -project (P.mask ρ O) u else 0

theorem projected_noisy [DecidableEq H] (hf : P.Full τ κ b p)
    (s : L) (u : I → O) (d : E → H →₀ ℕ) (e : E) :
    observed τ ρ κ b p d e =
      generators (P.mask ρ O) (fun j i => coeff (d j)
        (P.motion τ κ b p s (O.subtype ∘ u) i)) e +
        C s * MvPolynomial.map O.subtype (P.correction ρ u d e) := by
  rw [P.projected_coeff τ ρ κ b p hf d e,generators,P.map_mask,correction]
  let v := fun i => coeff (d e) (coeff (P.e i) (joint τ κ b p))
  split
  · next he =>
      have h : (fun i => coeff (d e) (P.motion τ κ b p s (O.subtype ∘ u) i)) =
          v + s • (O.subtype ∘ u) := by
        funext i
        simp only [v,motion,coeff_add,he,coeff_zero_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [h,map_add,map_smul,smul_eq_C_mul,map_neg,project_map,P.map_mask,
        mul_neg,Function.comp_def O.subtype u,add_neg_cancel_right]
  · next he =>
      have h : (fun i => coeff (d e) (P.motion τ κ b p s (O.subtype ∘ u) i)) = v := by
        funext i
        rw [motion,coeff_add,coeff_C,if_neg (Ne.symm he),add_zero]
      rw [h,map_zero,mul_zero,add_zero]

end Positions

end WeightedCube.Table

end

/-!
# Full coefficient boxes for bounded individual degree

Each table label occurs at most once among the displaced ambient
variables. A displacement in these labels preserves the individual
degree bound even when the center already contains independent motion
variables. The canonical box below keeps every nonzero joint term.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial Passage

variable {Ω α σ H I A A' : Type*} [CommRing A] [CommRing A'] {d : ℕ}

/-- Distinct ambient coordinates never use the same displacement. -/
def Distinct (τ : Ω → Option α) : Prop :=
  ∀ ⦃i j a⦄, τ i = some a → τ j = some a → i = j

/-- A uniform individual degree bound on the ambient polynomial. -/
def Bounded (d : ℕ) (p : MvPolynomial Ω A) : Prop := ∀ i, degreeOf i p ≤ d

theorem Bounded.map {p : MvPolynomial Ω A} (hp : Bounded d p) (φ : A →+* A') :
    Bounded d (MvPolynomial.map φ p) := by
  intro i
  apply degreeOf_le_iff.mpr
  intro e he
  exact (monomial_le_degreeOf i (support_map_subset _ _ he)).trans (hp i)

theorem point_degree [Nontrivial A] [DecidableEq α] (τ : Ω → Option α)
    (b : Ω → A) (i : Ω) (a : α) :
    degreeOf a (point τ b i) ≤ if τ i = some a then 1 else 0 := by
  rw [point]
  apply (degreeOf_add_le _ _ _).trans
  rw [degreeOf_C]
  apply max_le (Nat.zero_le _)
  cases h : τ i <;> simp [fill,h,degreeOf_X,eq_comm]

theorem distinct_sum [DecidableEq α] (τ : Ω → Option α) (hτ : Distinct τ)
    (a : α) (e : Ω →₀ ℕ) (he : ∀ i, e i ≤ d) :
    ∑ i ∈ e.support, e i * (if τ i = some a then 1 else 0) ≤ d := by
  classical
  by_cases hx : ∃ x, τ x = some a
  · obtain ⟨x,hx⟩ := hx
    rw [Finset.sum_eq_single x]
    · simpa only [if_pos hx,mul_one] using he x
    · intro i _ hi
      rw [if_neg fun h => hi (hτ h hx),mul_zero]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  · push Not at hx
    simp [hx]

theorem Bounded.local [Nontrivial A] {p : MvPolynomial Ω A} (hp : Bounded d p)
    (τ : Ω → Option α) (hτ : Distinct τ) (b : Ω → A) : Bounded d (localize τ b p) := by
  classical
  intro a
  conv_lhs => rw [p.as_sum,map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro e he
  rw [localize,eval₂Hom_monomial]
  apply (degreeOf_C_mul_le _ _ _).trans
  unfold Finsupp.prod
  apply (degreeOf_prod_le _ _ _).trans
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_))
    (distinct_sum τ hτ a e (fun i => (monomial_le_degreeOf i he).trans (hp i)))
  exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (point_degree τ b i a))

namespace Positions

/-- Any table containing every exponent of individual degree ≤d. -/
def Includes (P : Positions I α) (d : ℕ) : Prop :=
  ∀ a, (∀ j, a j ≤ d) → ∃ i, P.e i = a

theorem bounded_full [Nontrivial A] (P : Positions I α) (hP : P.Includes d)
    (τ : Ω → Option α) (hτ : Distinct τ) (κ : Ω → Option H)
    (b : Ω → A) {p : MvPolynomial Ω A} (hp : Bounded d p) : P.Full τ κ b p := by
  have h := (hp.map (C : A →+* MvPolynomial H A)).local τ hτ (point κ b)
  intro a ha
  apply hP
  intro j
  exact (monomial_le_degreeOf j ha).trans (h j)

variable [Fintype α]

/-- The standard index set of the full coefficient table. -/
abbrev Box (α : Type*) (d : ℕ) := α → Fin (d+1)

def box (α : Type*) [Fintype α] (d : ℕ) : Positions (Box α d) α where
  e := fun i => Finsupp.equivFunOnFinite.symm (fun a => (i a).val)
  inj := by
    intro i j h
    have he := Finsupp.equivFunOnFinite.symm.injective h
    exact funext fun a => Fin.ext (congrFun he a)
  lower := by
    intro i a ha
    have hl (j : α) : a j < d+1 := lt_of_le_of_lt (by simpa using ha j) (i j).isLt
    refine ⟨fun j => ⟨a j,hl j⟩,?_⟩
    ext j
    simp

theorem box_includes (d : ℕ) : (box α d).Includes d := by
  intro a ha
  refine ⟨fun j => ⟨a j,Nat.lt_succ_of_le (ha j)⟩,?_⟩
  ext j
  simp [box]

theorem box_size [DecidableEq α] (d : ℕ) : Fintype.card (Box α d) = (d+1) ^ Fintype.card α := by
  classical
  unfold Box
  rw [Fintype.card_fun,Fintype.card_fin]

theorem size_of_bounded {a : α →₀ ℕ} (ha : ∀ i, a i ≤ d) : size a ≤ d * Fintype.card α := by
  have he : size a ≤ ∑ _i ∈ a.support, d := Finset.sum_le_sum fun i _ => ha i
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at he
  exact he.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))

theorem box_order (d : ℕ) (i : Box α d) :
    size ((box α d).e i) ≤ d * Fintype.card α := by
  apply size_of_bounded
  intro a
  simpa [box] using Nat.le_of_lt_succ (i a).isLt

end Positions

end WeightedCube.Table

end

/-!
# Free variables retain scalar-test integrality under motion

A Gauss evaluation of a polynomial in a set of free variables detects
integrality coefficientwise. Replacing the free variables by their sum
with an independent displacement therefore preserves integrality at every
displacement coefficient. The coefficient ring may itself contain a
second family of formal variables.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial NoiseFree

variable {H I Ω J K L : Type*} [CommRing J] [Field K] [Field L] {O : Subring L}

structure Read (H J : Type*) [CommRing J] {L : Type*} [Field L] (O : Subring L) where
  ψ : MvPolynomial H J →+* L
  gauss : ∀ p, ψ p ∈ O ↔ ∀ d, ψ (C (coeff d p)) ∈ O

namespace Read

variable (R : Read H J O)

def scalar : J →+* L := R.ψ.comp C

def move : MvPolynomial H J →+* MvPolynomial H L :=
  (MvPolynomial.map R.ψ).comp expand

theorem move_C (a : J) : R.move (C a) = C (R.scalar a) := by
  rw [move,RingHom.comp_apply,expand,eval₂Hom_C,RingHom.comp_apply,map_C]
  rfl

theorem move_X (i : H) : R.move (X i) = C (R.ψ (X i)) + X i := by
  rw [move,RingHom.comp_apply,expand,eval₂Hom_X',map_add,map_C,map_X]

theorem move_const (p : MvPolynomial H J) : coeff 0 (R.move p) = R.ψ p := by
  change constantCoeff _ = _
  induction p using MvPolynomial.induction_on with
  | C a => rw [R.move_C,constantCoeff_C]; rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,R.move_X,map_add,constantCoeff_C,
      constantCoeff_X,add_zero]

theorem move_integral {p : MvPolynomial H J} (hp : R.ψ p ∈ O) (d : H →₀ ℕ) :
    coeff d (R.move p) ∈ O := by
  let V := O.comap R.scalar
  have hi (a) : coeff a p ∈ V := (R.gauss p).mp hp a
  let z : MvPolynomial H V := ∑ a ∈ p.support, monomial a ⟨coeff a p,hi a⟩
  have hz : MvPolynomial.map V.subtype z = p := by
    unfold z
    rw [map_sum]
    simp only [map_monomial,Subring.subtype_apply]
    exact p.as_sum.symm
  rw [move,RingHom.comp_apply,coeff_map]
  apply (R.gauss _).mpr
  intro e
  rw [← hz,← expand_map,coeff_map,coeff_map]
  exact (coeff e (coeff d (expand z))).2

theorem move_point (κ : Ω → Option H) (b : Ω → J) (i : Ω) :
    R.move (point κ b i) = point κ (R.ψ ∘ point κ b) i := by
  simp only [point,map_add,R.move_C,Function.comp_apply,fill]
  cases κ i <;> simp [R.move_X,scalar,add_assoc]

theorem read_eval (ι : K →+* J) (u : I → MvPolynomial H J) (p : MvPolynomial I K) :
    R.ψ (eval₂Hom (C.comp ι) u p) = eval₂Hom (R.scalar.comp ι) (R.ψ ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [scalar,eval₂Hom_C,RingHom.comp_apply]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X',Function.comp_apply]

theorem move_eval (ι : K →+* J) (u : I → MvPolynomial H J) (p : MvPolynomial I K) :
    R.move (eval₂Hom (C.comp ι) u p) =
      eval₂Hom (C.comp (R.scalar.comp ι)) (R.move ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂Hom_C,RingHom.comp_apply,R.move_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',eval₂Hom_X',Function.comp_apply]

theorem test_integral (ι : K →+* J) (u : I → MvPolynomial H J) (p : MvPolynomial I K)
    (hp : eval₂Hom (R.scalar.comp ι) (R.ψ ∘ u) p ∈ O) (d : H →₀ ℕ) :
    coeff d (eval₂Hom (C.comp (R.scalar.comp ι)) (R.move ∘ u) p) ∈ O := by
  rw [← R.move_eval]
  apply R.move_integral
  rwa [R.read_eval]

end Read

end WeightedCube.Table

end

/-!
# Coordinate motions as actual translations of the free variables

The jointly expanded ambient polynomial gives the reference table over
a polynomial ring. Moving its free variables inside that ring and then
reading it in a Gauss field agrees identically with computing the table
at the shifted point. This discharges the test integrality required by
the motion argument.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial Jet

variable {Ω α σ H I E J K L : Type*} [CommRing J] [Field K] [Field L] {O : Subring L}

namespace Read

variable (R : Read H J O) (τ : Ω → Option α) (κ : Ω → Option H)
    (b : Ω → J) (p : MvPolynomial Ω J)

theorem move_joint :
    MvPolynomial.map R.move (joint τ κ b p) =
      joint τ κ (R.ψ ∘ point κ b) (MvPolynomial.map R.scalar p) := by
  have he : R.move ∘ point κ b = point κ (R.ψ ∘ point κ b) := funext (R.move_point κ b)
  have hc : R.move.comp C = C.comp R.scalar := RingHom.ext R.move_C
  rw [joint,RingHom.comp_apply,map_localize,he,map_map,hc,joint,RingHom.comp_apply,map_map]

variable (P : Positions I α) (s : J) (u : I → J)

theorem move_table :
    R.move ∘ P.motion τ κ b p s u =
      P.motion τ κ (R.ψ ∘ point κ b) (MvPolynomial.map R.scalar p)
        (R.scalar s) (R.scalar ∘ u) := by
  funext i
  rw [Function.comp_apply,Positions.motion,map_add,← coeff_map,R.move_joint,R.move_C,
    map_mul,Positions.motion,Function.comp_apply]

theorem at_zero (A : Chart I K O) (hy : A.y = R.ψ ∘ P.motion τ κ b p s u) (i : I) :
    coeff 0 (P.motion τ κ (R.ψ ∘ point κ b) (MvPolynomial.map R.scalar p)
      (R.scalar s) (R.scalar ∘ u) i) = A.y i := by
  rw [← R.move_table,hy,Function.comp_apply,R.move_const,Function.comp_apply]

theorem bounded (A : Chart I K O) (ι : K →+* J) (hι : A.ι = R.scalar.comp ι)
    (hy : A.y = R.ψ ∘ P.motion τ κ b p s u) {M : ℕ}
    (f : MvPolynomial I K) (hf : A.Test M f) (d : H →₀ ℕ) :
    coeff d (eval₂Hom (C.comp A.ι)
      (P.motion τ κ (R.ψ ∘ point κ b) (MvPolynomial.map R.scalar p)
        (R.scalar s) (R.scalar ∘ u)) f) ∈ O := by
  rw [← R.move_table,hι]
  apply R.test_integral
  rw [← hι,← hy]
  exact hf.2

end Read

end WeightedCube.Table

end

/-!
# Interchanging the independent free and noise variables

Gauss evaluation in two successive sets of variables can be read in
either order. The proof works for arbitrary coefficient rings and never
needs a rational-function representation of a point.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial

variable {H I J L : Type*} [CommRing J] [Field L] {O : Subring L}

theorem swap_X (i : H) :
    swap (X i : MvPolynomial H (MvPolynomial I J)) = C (X i) :=
  eval₂Hom_X' _ _ _

theorem swap_coeff (p : MvPolynomial H (MvPolynomial I J)) (d : H →₀ ℕ) (e : I →₀ ℕ) :
    coeff d (coeff e (swap p)) = coeff e (coeff d p) := by
  classical
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [swap_C,coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,swap_X,mul_comm _ (C _),coeff_C_mul,mul_comm,coeff_mul_X',coeff_mul_X']
    split
    · exact hp _
    · rw [coeff_zero]

theorem map_nested {Ω α J' : Type*} [CommRing J'] (φ : J →+* J') (τ : Ω → Option α)
    (κ : Ω → Option H) (b : Ω → J) (p : MvPolynomial Ω J) :
    MvPolynomial.map (MvPolynomial.map φ) (joint τ κ b p) =
      joint τ κ (φ ∘ b) (MvPolynomial.map φ p) := by
  have he : MvPolynomial.map φ ∘ point κ b = point κ (φ ∘ b) := funext (map_point φ κ b)
  have hc : (MvPolynomial.map (σ := H) φ).comp C = C.comp φ := by
    apply RingHom.ext
    intro a
    exact map_C _ _
  rw [joint,RingHom.comp_apply,map_localize,he,map_map,hc,joint,RingHom.comp_apply,map_map]

namespace Read

variable (R : Read H (MvPolynomial I J) O) (N : Read I J O)

theorem nested (hn : R.scalar = N.ψ) (p : MvPolynomial H (MvPolynomial I J)) :
    R.ψ p ∈ O ↔ ∀ d e, R.ψ (C (C (coeff e (coeff d p)))) ∈ O := by
  have h (a : MvPolynomial I J) : R.ψ (C a) = N.ψ a := congrArg (fun φ => φ a) hn
  rw [R.gauss]
  apply forall_congr'
  intro d
  simp only [h]
  rw [N.gauss]

/-- Read the noise variables over the already free coefficient ring. -/
def transpose (hn : R.scalar = N.ψ) : Read I (MvPolynomial H J) O where
  ψ := R.ψ.comp swap
  gauss := by
    intro p
    simp only [RingHom.comp_apply,swap_C]
    rw [R.nested N hn]
    simp only [swap_coeff]
    constructor
    · intro hp e
      apply (R.gauss _).mpr
      intro d
      rw [coeff_map]
      exact hp d e
    · intro hp d e
      have he := (R.gauss _).mp (hp e) d
      rw [coeff_map] at he
      exact he

theorem transposed_scalar (hn : R.scalar = N.ψ) (a : MvPolynomial H J) :
    (R.transpose N hn).scalar a = R.ψ (MvPolynomial.map C a) := by
  rw [scalar,RingHom.comp_apply,transpose,RingHom.comp_apply,swap_C]

theorem variable_integral {A : Type*} [CommRing A] (M : Read H A O) (i : H) :
    M.ψ (X i) ∈ O := by
  classical
  apply (M.gauss _).mpr
  intro d
  rw [coeff_X']
  split
  · rw [map_one,map_one]
    exact O.one_mem
  · rw [map_zero,map_zero]
    exact O.zero_mem

end Read

end WeightedCube.Table

end

/-!
# The smaller table and its raw coordinates on the internal faces

An internal displacement i is omitted by erasing i in the mask. This
specialization commutes with every requested coefficient extraction.
When the requested raw labels are disjoint from the internal labels,
their values are constant throughout the internal chart.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table

open MvPolynomial NoiseFree

variable {Ω α σ H E T L : Type*} [Field L] (τ : Ω → Option α) (ρ : α → Option σ)
    (κ : Ω → Option H) (b : Ω → L) (p : MvPolynomial Ω L)
    (d : E → H →₀ ℕ) (r : T → Ω)

/-- A table of coefficients, with the indicated raw coordinates appended. -/
def dataset : E ⊕ T → MvPolynomial σ L :=
  Sum.elim (observed τ ρ κ b p d) (internal τ ρ b ∘ r)

/-- The indicated raw labels receive no internal displacement. -/
def Outside : Prop := ∀ t, (τ (r t)).bind ρ = none

theorem outside_constant (h : Outside τ ρ r) (t : T) :
    internal τ ρ b (r t) = C (b (r t)) := by
  have hh := h t
  simp only [internal,fill]
  cases he : τ (r t) with
  | none => simp
  | some j =>
    rw [he] at hh
    change ρ j = none at hh
    simp [hh]

theorem dataset_eq (h : Outside τ ρ r) :
    dataset τ ρ κ b p d r = appendRaw (observed τ ρ κ b p d) (b ∘ r) := by
  funext j
  cases j <;> simp [dataset,appendRaw,outside_constant τ ρ b r h]

variable [DecidableEq σ]

def erase (i : σ) (a : α) : Option σ :=
  if ρ a = some i then none else ρ a

theorem erase_internal (i : σ) :
    face i ∘ internal τ ρ b = internal τ (erase ρ i) b := by
  funext x
  simp only [Function.comp_apply,internal,fill,face,map_add,eval₂Hom_C]
  cases τ x with
  | none => simp
  | some a =>
    cases he : ρ a with
    | none => simp [erase,he]
    | some j =>
      by_cases hij : j = i <;> simp [erase,he,hij]

theorem erase_observed (i : σ) :
    face i ∘ observed τ ρ κ b p d = observed τ (erase ρ i) κ b p d := by
  have hc : (face (F := L) i).comp C = C := by
    apply RingHom.ext
    intro x
    exact eval₂Hom_C _ _ _
  funext e
  rw [Function.comp_apply,observed,← coeff_map,map_localize,erase_internal,map_map,hc]
  rfl

theorem erase_dataset (i : σ) :
    face i ∘ dataset τ ρ κ b p d r = dataset τ (erase ρ i) κ b p d r := by
  funext j
  cases j with
  | inl e => exact congrFun (erase_observed τ ρ κ b p d i) e
  | inr t => exact congrFun (erase_internal τ ρ b i) (r t)

theorem witness_dataset {Γ F : Type*} [LinearOrder Γ] [Field F] {O : Subring L}
    {ν : L → Γ} {π : O →+* F} {q : Γ} {s : L} {B : ℕ}
    (ho : Outside τ ρ r) (hν : Minor.Compares O.subtype ν)
    (hπ : ∀ a, π a ≠ 0 ↔ IsUnit a) (hq : q ≤ ν 0)
    (f : MvPolynomial (E ⊕ T) L) (hf : f.totalDegree ≤ B)
    (hdrop : ¬ Above ν q (evaluate s (dataset τ ρ κ b p d r) f))
    (hfaces : ∀ i, Above ν q (evaluate s (dataset τ (erase ρ i) κ b p d r) f)) :
    ∃ w, w ≠ 0 ∧ Witness π s (observed τ ρ κ b p d) B w ∧ ∀ i, face i w = 0 := by
  obtain ⟨w,hw,hf',he⟩ := witness_of_drop hν hπ hf hq hdrop (by
    intro i
    rw [erase_dataset]
    exact hfaces i)
  rw [dataset_eq τ ρ κ b p d r ho] at hf'
  exact ⟨w,hw,hf'.remove_raw,he⟩

end WeightedCube.Table

end

/-!
# A chart built from independent polynomial noise

Given a coefficientwise Gauss evaluation, insert a noise variable of
the specified scale in every coordinate. Translation in these independent
variables proves the full scaled Hasse stability of the resulting chart.
The noiseless entries may themselves be polynomials in free variables.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table.Read

open MvPolynomial Jet

variable {Ω α H I J K L : Type*} [CommRing J] [Field K] [Field L] {O : Subring L}

def noisy (ι : K →+* J) (b : I → J) (s : K) (i : I) : MvPolynomial I J :=
  C (b i) + C (ι s) * X i

section Noise

variable (R : Read I J O) (ι : K →+* J) (b : I → J) (s : K)

theorem move_noisy (i : I) :
    R.move (noisy ι b s i) =
      C (R.ψ (noisy ι b s i)) + C (R.scalar (ι s)) * X i := by
  simp only [noisy,map_add,map_mul,R.move_C,R.move_X,mul_add,add_assoc]
  rfl

theorem move_hasse (p : MvPolynomial I K) :
    R.move (eval₂Hom (C.comp ι) (noisy ι b s) p) =
      MvPolynomial.map (eval₂Hom (R.scalar.comp ι) (R.ψ ∘ noisy ι b s)) (taylor s p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [taylor,eval₂Hom_C,RingHom.comp_apply,R.move_C,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [taylor,eval₂Hom_X',R.move_noisy,map_add,map_C,map_mul,map_X,eval₂Hom_C,
      RingHom.comp_apply,Function.comp_apply]

def chart : Chart I K O where
  ι := R.scalar.comp ι
  y := R.ψ ∘ noisy ι b s
  s := s
  stable := by
    intro p hp d
    rw [← coeff_map,← R.move_hasse]
    apply R.move_integral
    rwa [R.read_eval]

theorem chart_map (p : MvPolynomial I K) :
      MvPolynomial.map R.scalar (eval₂Hom (C.comp ι) (noisy ι b s) p) =
        noise (R.scalar.comp ι) (R.scalar ∘ b) s p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [noise,eval₂Hom_C,RingHom.comp_apply,map_C]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,hp]
      simp only [noise,noisy,eval₂Hom_X',map_add,map_C,map_mul,map_X,
        RingHom.comp_apply,Function.comp_apply]

theorem chart_integral (p : MvPolynomial I K) :
    eval₂Hom (R.chart ι b s).ι (R.chart ι b s).y p ∈ O ↔
      ∀ d, coeff d (noise (R.scalar.comp ι) (R.scalar ∘ b) s p) ∈ O := by
  change eval₂Hom (R.scalar.comp ι) (R.ψ ∘ noisy ι b s) p ∈ O ↔ _
  rw [← R.chart_map,← R.read_eval,R.gauss]
  simp only [coeff_map]
  rfl

end Noise

section Nested

variable (R : Read H (MvPolynomial I J) O) (N : Read I J O) (hn : R.scalar = N.ψ)
    (P : Positions I α) (τ : Ω → Option α) (κ : Ω → Option H)
    (ι : K →+* J) (b : Ω → J) (p : MvPolynomial Ω J) (s : K)

/-- The concrete comparison chart. Its noiseless observation is the
table at the free point, with a fresh independent noise for each row. -/
def comparison : Chart I K O :=
  (R.transpose N hn).chart (C.comp ι)
    (fun i => coeff (P.e i) (joint τ κ b p)) s

theorem comparison_scalar :
    (R.comparison N hn P τ κ ι b p s).ι = R.scalar.comp (C.comp ι) := by
  apply RingHom.ext
  intro a
  change (R.transpose N hn).scalar (C (ι a)) = R.scalar (C (ι a))
  rw [R.transposed_scalar,map_C]
  rfl

theorem comparison_y :
    (R.comparison N hn P τ κ ι b p s).y =
      R.ψ ∘ P.motion τ κ (C ∘ b) (MvPolynomial.map C p) (C (ι s)) X := by
  funext i
  change R.ψ (swap (C (coeff (P.e i) (joint τ κ b p)) + C (C (ι s)) * X i)) =
    R.ψ (P.motion τ κ (C ∘ b) (MvPolynomial.map C p) (C (ι s)) X i)
  rw [map_add,map_mul,swap_C,swap_C,swap_X,map_C,Positions.motion,← map_nested,
    coeff_map,map_mul]

end Nested

end WeightedCube.Table.Read

end
