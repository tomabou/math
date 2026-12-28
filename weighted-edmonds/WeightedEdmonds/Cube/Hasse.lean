import WeightedEdmonds.Cube.Orbit

/-!
# Obtaining test stability from the independent-noise chart bound

The chart bound concerns p(T(z)b+sU) with free U. Substituting T(z)U
for U is integral. This proves integrality of p(T(z)(b+sU)) and hence
the coefficientwise stability required by the transport argument.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Jet.Action

open MvPolynomial

variable {I σ K L A A' : Type*} [Field K] [Field L] {O : Subring L}
    [CommRing A] [CommRing A'] [Fintype I]

/-- The vector T(z)U. -/
def twist (T : Matrix I I (MvPolynomial σ A)) (i : I) :
    MvPolynomial σ (MvPolynomial I A) :=
  ∑ j, MvPolynomial.map C (T i j) * C (X j)

def inner (T : Matrix I I (MvPolynomial σ A)) :
    MvPolynomial I A →+* MvPolynomial σ (MvPolynomial I A) :=
  eval₂Hom (C.comp C) (twist T)

/-- Keep the outer variables z and apply T(z) to the inner tuple U. -/
def change (T : Matrix I I (MvPolynomial σ A)) :
    MvPolynomial σ (MvPolynomial I A) →+* MvPolynomial σ (MvPolynomial I A) :=
  eval₂Hom (inner T) X

theorem map_inner (φ : A →+* A') (T : Matrix I I (MvPolynomial σ A))
    (q : MvPolynomial I A) : MvPolynomial.map (MvPolynomial.map φ) (inner T q) =
      inner (T.map (MvPolynomial.map φ)) (MvPolynomial.map φ q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [inner,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    have he : (MvPolynomial.map (σ := I) φ).comp C = C.comp φ := by
      apply RingHom.ext
      intro a
      exact map_C _ _
    simp only [inner,eval₂Hom_X',twist,map_sum,map_mul,map_map,he,map_C,map_X,
      Matrix.map_apply]

theorem map_change (φ : A →+* A') (T : Matrix I I (MvPolynomial σ A))
    (q : MvPolynomial σ (MvPolynomial I A)) :
    MvPolynomial.map (MvPolynomial.map φ) (change T q) =
      change (T.map (MvPolynomial.map φ)) (MvPolynomial.map (MvPolynomial.map φ) q) := by
  unfold change
  induction q using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,map_inner,map_C,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,eval₂Hom_X',map_X,eval₂Hom_X']

theorem change_outer (T : Matrix I I (MvPolynomial σ A)) (q : MvPolynomial σ A) :
    change T (MvPolynomial.map C q) = MvPolynomial.map C q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [map_C,change,eval₂Hom_C,inner,eval₂Hom_C,RingHom.comp_apply]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_X,change,eval₂Hom_X']

/-- The chart expression with genuinely independent added noise. -/
def chartNoise (G : Gauss I K O) (T : Matrix I I (MvPolynomial σ L)) :
    MvPolynomial I K →+* MvPolynomial σ (MvPolynomial I L) :=
  eval₂Hom (C.comp (C.comp G.ι))
    (fun i => (∑ j, MvPolynomial.map C (T i j) * C (C (G.b j))) +
      C (C (G.ι G.s) * X i))

theorem changed_atom (G : Gauss I K O) (T : Matrix I I (MvPolynomial σ K)) (i : I) :
    change (T.map (MvPolynomial.map G.ι))
      (chartNoise G (T.map (MvPolynomial.map G.ι)) (X i)) =
      MvPolynomial.map (noise G.ι G.b G.s) (applyPoly T (X i)) := by
  let N := T.map (MvPolynomial.map G.ι)
  have hc (a : L) : change N (C (C a)) = C (C a) := by
    rw [change,eval₂Hom_C,inner,eval₂Hom_C,RingHom.comp_apply]
  have hx : change N (C (X i)) = twist N i := by
    rw [change,eval₂Hom_C,inner,eval₂Hom_X']
  have hcoef : (noise G.ι G.b G.s).comp C = C.comp G.ι := by
    apply RingHom.ext
    intro a
    exact eval₂Hom_C _ _ _
  change change N (chartNoise G N (X i)) = _
  rw [chartNoise,eval₂Hom_X',map_add,map_sum,map_mul,map_mul,hc,hx]
  simp only [map_mul,change_outer,hc,twist,applyPoly,eval₂Hom_X',map_sum,
    map_map,hcoef,map_C,Finset.mul_sum]
  simp only [noise,eval₂Hom_X',map_add,map_mul,N,Matrix.map_apply,map_map,mul_add,
    Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem changed (G : Gauss I K O) (T : Matrix I I (MvPolynomial σ K))
    (p : MvPolynomial I K) :
    change (T.map (MvPolynomial.map G.ι))
      (chartNoise G (T.map (MvPolynomial.map G.ι)) p) =
      MvPolynomial.map (noise G.ι G.b G.s) (applyPoly T p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [chartNoise,change,inner,applyPoly,noise,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,map_mul,hp,changed_atom]

/-- Lower bound for tests evaluated on the moved center plus independent noise. -/
def NoiseBound (G : Gauss I K O) (T : Matrix I I (MvPolynomial σ K)) (M : ℕ) : Prop :=
  ∀ p, G.chart.Test M p → ∃ Q : MvPolynomial σ (MvPolynomial I O),
    MvPolynomial.map (MvPolynomial.map O.subtype) Q =
      chartNoise G (T.map (MvPolynomial.map G.ι)) p

theorem stable_of_noise (G : Gauss I K O) {T : Matrix I I (MvPolynomial σ K)} {M : ℕ}
    (T₀ : Matrix I I (MvPolynomial σ O))
    (hT : T₀.map (MvPolynomial.map O.subtype) = T.map (MvPolynomial.map G.ι))
    (h : NoiseBound G T M) : Stable G.chart T M := by
  intro p hp d
  rw [← observation_poly, coeff_map]
  apply (G.integral _).mpr
  intro e
  obtain ⟨Q,hQ⟩ := h p hp
  have he := map_change O.subtype T₀ Q
  rw [hT,hQ,changed] at he
  rw [← coeff_map,← he,coeff_map,coeff_map]
  exact (coeff e (coeff d (change T₀ Q))).2

theorem stable_table {α : Type*} (P : Table.Positions I α) (ρ : α → Option σ)
    (G : Gauss I K O) {M : ℕ} (h : NoiseBound G (P.family ρ K) M) :
    Stable G.chart (P.family ρ K) M := by
  apply stable_of_noise G (P.family ρ O) _ h
  rw [P.family_map,P.family_map]

end WeightedCube.Jet.Action

end

/-!
# Detection of a witness made from a bounded motion

At a chart satisfying the second cube criterion there cannot be a
nonzero noise-independent residue built from the projected coefficients
of a motion which vanishes on every coordinate face. The generators may
differ from those projections by arbitrary integral errors of scale s.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor Jet Lift Passage

variable {σ I J E T K L F : Type*} [Field K] [Field L] [Field F] {O : Subring L}

def face [DecidableEq σ] (i : σ) : MvPolynomial σ F →+* MvPolynomial σ F :=
  eval₂Hom C (fun j => if j = i then 0 else X j)

theorem face_coeff [DecidableEq σ] (i : σ) (w : MvPolynomial σ F)
    (d : σ →₀ ℕ) (hd : d i = 0) : coeff d (face i w) = coeff d w := by
  induction w using MvPolynomial.induction_on generalizing d with
  | C a => rw [face,eval₂Hom_C]
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp _ hd,hq _ hd]
  | mul_X p j hp =>
    rw [map_mul]
    have hx : face i (X j : MvPolynomial σ F) = if j = i then 0 else X j :=
      eval₂Hom_X' _ _ _
    rw [hx]
    split
    · rename_i he
      subst j
      rw [mul_zero,coeff_zero,coeff_mul_X',if_neg (by simpa using hd)]
    · rw [coeff_mul_X',coeff_mul_X']
      split
      · exact hp _ (by simp [hd])
      · rfl

theorem proper_of_faces [DecidableEq σ] (w : MvPolynomial σ F)
    (h : ∀ i, face i w = 0) : ProperZero w := by
  rintro d ⟨i,hi⟩
  rw [← face_coeff i w d hi,h,coeff_zero]

variable [Fintype I] {D M : ℕ} [DecidableEq (Index I D)] (A : Chart I K O)
    (f : T → MvPolynomial I L) (p : Index I D → T)

theorem motion_span (hn : (cols (coefficients D f) p).det ≠ 0)
    (ht : ∀ t, f t ∈ A.layer M)
    (h : I → MvPolynomial J L) (h0 : ∀ i, coeff 0 (h i) = A.y i)
    (hint : ∀ q, A.Test M q → ∀ d, coeff d (eval₂Hom (C.comp A.ι) h q) ∈ O)
    (d : J →₀ ℕ) (hd : size d ≤ D) :
    (fun i => coeff d (h i)) ∈ Submodule.span O (Set.range (augmented A.y f p)) := by
  by_cases he : d = 0
  · subst d
    exact Submodule.subset_span ⟨none,funext (fun i => (h0 i).symm)⟩
  have hv := A.motion_mem h h0 hint (⟨d,he,hd⟩ : Index J D)
  have hq := inverse_span A (RingHom.id L) f p hn
    (fun t => show MvPolynomial.map (RingHom.id L) (f t) ∈ A.layer M by
      rw [show MvPolynomial.map (RingHom.id L) (f t) = f t from by
        ext e
        rw [coeff_map,RingHom.id_apply]]
      exact ht t) hv
  refine Submodule.span_mono ?_ hq
  rintro _ ⟨j,rfl⟩
  exact ⟨some j,rfl⟩

theorem motion_generators (hn : (cols (coefficients D f) p).det ≠ 0)
    (ht : ∀ t, f t ∈ A.layer M)
    (h : I → MvPolynomial J L) (h0 : ∀ i, coeff 0 (h i) = A.y i)
    (hint : ∀ q, A.Test M q → ∀ d, coeff d (eval₂Hom (C.comp A.ι) h q) ∈ O)
    (d : E → J →₀ ℕ) (hd : ∀ e, size (d e) ≤ D) (mask : I → MvPolynomial σ O) :
    ∀ e, generators mask (fun a i => coeff (d a) (h i)) e ∈
      Submodule.span O (Set.range (generators mask (augmented A.y f p))) := by
  intro e
  let P := project (fun i => MvPolynomial.map O.subtype (mask i))
  have hm := motion_span A f p hn ht h h0 hint (d e) (hd e)
  have hp := projected_span P 0 (augmented A.y f p) hm
  simpa only [shift_zero,Function.comp_def,RingHom.id_apply] using hp

theorem motion_detected [DecidableEq σ] [Fintype E]
    (hn : (cols (coefficients D f) p).det ≠ 0)
    (ht : ∀ t, f t ∈ A.layer M)
    (h : I → MvPolynomial J L) (h0 : ∀ i, coeff 0 (h i) = A.y i)
    (hint : ∀ q, A.Test M q → ∀ d, coeff d (eval₂Hom (C.comp A.ι) h q) ∈ O)
    (d : E → J →₀ ℕ) (hd : ∀ e, size (d e) ≤ D) (mask : I → MvPolynomial σ O)
    {B : ℕ} {π : O →+* F} {s : L} {w : MvPolynomial σ F}
    (hdet : DetectsProper (space π s (generators mask (augmented A.y f p)) B))
    (g : E → MvPolynomial σ L) (δ : E → MvPolynomial σ O)
    (hg : ∀ e, g e = generators mask (fun a i => coeff (d a) (h i)) e +
      C s * MvPolynomial.map O.subtype (δ e))
    (hw : Witness π s g B w) (hface : ∀ i, face i w = 0) : w = 0 := by
  have hm : w ∈ space π s g B := Submodule.subset_span hw
  rw [eq_of_error π s _ g δ hg B] at hm
  exact hdet w (le_of_span π s _ _ (motion_generators A f p hn ht h h0 hint d hd mask) B hm)
    (proper_of_faces w hface)

end WeightedCube.NoiseFree

end

/-!
# A top Hasse coefficient survives every translation

Over any commutative ring, let d be an exponent whose total degree
dominates all monomials of a polynomial p. The coefficient at d in the
displacement variables of p(U+V) is the constant polynomial with value
p[d]. Applied after reduction at a valuation minimum, this identifies
the residue of the witness obtained by Hasse differentiation.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Jet Passage

variable {E σ A A' L : Type*} [CommRing A] [CommRing A'] [Field L]

/-- Expand the noise variables by a second independent displacement. -/
def expand : MvPolynomial E A →+* MvPolynomial E (MvPolynomial E A) :=
  eval₂Hom (C.comp C) (fun i => C (X i) + X i)

theorem expand_map (φ : A →+* A') (p : MvPolynomial E A) :
    MvPolynomial.map (MvPolynomial.map φ) (expand p) = expand (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [expand,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [expand,eval₂Hom_X',map_add,map_X,map_C]

private def TopRule (p : MvPolynomial E A) : Prop :=
  ∀ d, (∀ e ∈ p.support, size e ≤ size d) → coeff d (expand p) = C (coeff d p)

private theorem top_constant (a : A) : TopRule (C a : MvPolynomial E A) := by
  classical
  intro d _
  rw [expand,eval₂Hom_C,RingHom.comp_apply,coeff_C,coeff_C]
  split <;> simp

private theorem top_mul_X (p : MvPolynomial E A) (i : E) (hp : TopRule p) :
    TopRule (p * X i) := by
  classical
  intro d hd
  have he (e : E →₀ ℕ) (he : e ∈ p.support) : size e + 1 ≤ size d := by
    have hh : e + Finsupp.single i 1 ∈ (p * X i).support := by
      rw [mem_support_iff,coeff_mul_X]
      exact mem_support_iff.mp he
    simpa only [size_add,size_single] using hd _ hh
  have hz : coeff d p = 0 := by
    by_contra h
    exact (Nat.not_succ_le_self _) (he _ (mem_support_iff.mpr h))
  have hx : expand (X i : MvPolynomial E A) = C (X i) + X i := eval₂Hom_X' _ _ _
  rw [map_mul,hx,mul_add,coeff_add,mul_comm _ (C (X i)),coeff_C_mul,
    hp d (fun e h => Nat.le_of_succ_le (he e h)),hz,map_zero,mul_zero,zero_add,
    coeff_mul_X',coeff_mul_X']
  split
  · next hi =>
      have hl : Finsupp.single i 1 ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      have hs := congrArg size (tsub_add_cancel_of_le hl)
      rw [size_add,size_single] at hs
      exact hp _ (fun e h => by have := he e h; omega)
  · exact (map_zero _).symm

theorem top_coeff (p : MvPolynomial E A) (d : E →₀ ℕ)
    (hd : ∀ e ∈ p.support, size e ≤ size d) :
    coeff d (expand p) = C (coeff d p) := by
  classical
  have hm (e : E →₀ ℕ) (a : A) : TopRule (monomial e a) :=
    MvPolynomial.induction_on_monomial (motive := TopRule) top_constant top_mul_X e a
  rw [p.as_sum,map_sum,coeff_sum,coeff_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  apply hm
  intro u hu
  have hu' := mem_support_iff.mp hu
  rw [coeff_monomial] at hu'
  split at hu'
  · next h => exact h ▸ hd e he
  · exact (hu' rfl).elim

/-- Pick a surviving noise coefficient of maximum total degree. -/
theorem exists_top {p : MvPolynomial E A} (hp : p ≠ 0) :
    ∃ d, coeff d p ≠ 0 ∧ ∀ e ∈ p.support, size e ≤ size d := by
  have hs : p.support.Nonempty := by
    by_contra hn
    apply hp
    ext e
    rw [coeff_zero]
    by_contra hz
    exact hn ⟨e,mem_support_iff.mpr hz⟩
  obtain ⟨d,hd,hh⟩ := p.support.exists_max_image size hs
  exact ⟨d,mem_support_iff.mp hd,hh⟩

theorem evaluate_taylor (s : L) (g : E → MvPolynomial σ L) (p : MvPolynomial E L) :
    MvPolynomial.map (evaluate s g) (taylor s p) = expand (evaluate s g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [evaluate,taylor,expand,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp only [evaluate,taylor,expand,eval₂Hom_X',eval₂Hom_C,RingHom.comp_apply,
      map_add,map_C,map_mul,map_X,mul_add,add_assoc]

theorem hasse_degree (p : MvPolynomial E L) (s : L) (d : E →₀ ℕ) :
    (coeff d (taylor s p)).totalDegree ≤ p.totalDegree := by
  by_cases h : coeff d (taylor s p) = 0
  · simp [h]
  · exact (Nat.le_add_left _ _).trans (taylor_joint s p d h)

end WeightedCube.NoiseFree

end

/-!
# Transferring the motion argument to the comparison chart

The moving point in the last step of Section 30 can differ from the
stable reference point. A third table, with its own valued and residue
fields, needs matching integral rank tests but no orbit stability or
degree condition on its own observation variety. The centered scalar
tests at this third point only have to belong to its layer.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Table.Positions

open MvPolynomial Minor Lift Jet Jet.Action NoiseFree

variable {α σ I T E' J N K F F' L L' Γ : Type*} [Field K] [Field F] [Field F']
    [Field L] [Field L'] {O : Subring L} {O' : Subring L'} [Fintype I] [Fintype α]
    (P : Positions I α) (ρ : α → Option σ)
    {D M : ℕ} [DecidableEq (Index I D)]

variable [Fintype σ] [Fintype T] [Fintype J] [DecidableEq J] [Fintype N]
    [Algebra (Params σ F) F'] [IsFractionRing (Params σ F) F']
    [LinearOrder Γ]
    {ν : L → Γ} {ν' : L' → Γ}
    {S : Finset (σ →₀ ℕ)} {B R : ℕ}
    {π : O →+* F} {π' : O' →+* F'}
    {M₀ : Matrix J (S ⊕ N) L} {R₀ : J → Row σ F N}
    {M' : Matrix J (S ⊕ N) L'} {R' : J → Row σ F' N}

variable {Ξ H E : Type*} [Fintype Ξ] [Fintype E] [DecidableEq σ] {u : ℕ}

variable {L₂ F₂ : Type*} [Field L₂] [Field F₂] {O₂ : Subring L₂}
    {π₂ : O₂ →+* F₂} {ν₂ : L₂ → Γ}
    {M₂ : Matrix J (S ⊕ N) L₂} {R₂ : J → Row σ F₂ N}

/-- Detection on the comparison chart, using a stable reference chart. -/
theorem comparison_zero
    (G : Gauss I K O) (A' : Chart I K O')
    (hπ : ∀ x, π x ≠ 0 ↔ IsUnit x) (hsurj : Function.Surjective π)
    (hπ' : ∀ x, π' x ≠ 0 ↔ IsUnit x) (hsurj' : Function.Surjective π')
    (hν : Compares O.subtype ν) (hν' : Compares O'.subtype ν')
    (hn : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M)
    (hmD : D ≤ M) (hy₀ : ∀ i, G.y i ∈ O)
    (hs : G.s ≠ 0) (hv : G.SameValues)
    (g : I → MvPolynomial Ξ K) (hg : ∀ i, (g i).totalDegree ≤ u)
    (x : Ξ → L) (hb : ∀ i, eval₂Hom G.ι x (g i) = G.b i)
    (hcount : (Fintype.card Ξ + u * (R+1)).choose (u * (R+1)) < 2 ^ (R+1))
    (f : T → MvPolynomial I L) (hspan : G.chart.layer M = Submodule.span O (Set.range f))
    (p : Index I D → T) (hp : Optimal ν (coefficients D f) p)
    (ψ : L →+* L') (κ : O →+* O') (hκ : ∀ a, (κ a : L') = ψ (a : L))
    (hι : A'.ι = ψ.comp G.ι)
    (hφ : ∀ a, π' (κ a) = baseMap σ F F' (π a))
    (r : σ → O') (hr : π' ∘ r = generic σ F F')
    (hy : A'.y = (P.tr (fill ρ (O'.subtype ∘ r))).mulVec (ψ ∘ G.y))
    (horbit : NoiseBound G (P.family ρ K) M)
    (u' : E' → I → L')
    (hu' : ∀ j, ∃ c : O', (fun i => u' j i - c.val * A'.y i) ∈ A'.Lambda D M)
    (hm : Represents O.subtype π M₀ R₀) (hm' : Represents O'.subtype π' M' R')
    (U : Slots σ (Option (Index I D)) N)
    (hc : U.Complete M₀ (G.ι G.s)
      (generators (P.mask ρ O) (augmented G.y f p)) B)
    (ha : ∀ j, Achievable (G.ι G.s) (generators (P.mask ρ O) (augmented G.y f p)) B
      (NoiseFree.unpack (U.basis L) M₀ j))
    (η : N → MvPolynomial E' (MvPolynomial σ O'))
    (hrow : ∀ j, Achievable (ψ (G.ι G.s)) (generators (P.mask ρ O') u') B
      (NoiseFree.unpack (mapped O'.subtype η) M' j))
    (hvals : ∀ q : J → S ⊕ N, ν (cols M₀ q).det = ν' (cols M' q).det)
    (hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ)
    (A₂ : Chart I K O₂) (hπ₂ : ∀ x, π₂ x ≠ 0 ↔ IsUnit x)
    (hν₂ : Compares O₂.subtype ν₂) (hm₂ : Represents O₂.subtype π₂ M₂ R₂)
    (hmvals : ∀ q : J → S ⊕ N, ν (cols M₀ q).det = ν₂ (cols M₂ q).det)
    (f₂ : T → MvPolynomial I L₂) (ht : ∀ t, f₂ t ∈ A₂.layer M)
    (hfvals : ν (cols (coefficients D f) p).det = ν₂ (cols (coefficients D f₂) p).det)
    (hz : ν 0 = ν₂ 0)
    (hc₂ : U.Complete M₂ (A₂.ι A₂.s)
      (generators (P.mask ρ O₂) (augmented A₂.y f₂ p)) B)
    (h : I → MvPolynomial H L₂) (h0 : ∀ i, coeff 0 (h i) = A₂.y i)
    (hint : ∀ q, A₂.Test M q → ∀ d, coeff d (eval₂Hom (C.comp A₂.ι) h q) ∈ O₂)
    (d : E → H →₀ ℕ) (hd : ∀ e, Passage.size (d e) ≤ D)
    (a : E → MvPolynomial σ L₂) (δ : E → MvPolynomial σ O₂)
    (he : ∀ e, a e = generators (P.mask ρ O₂) (fun j i => coeff (d j) (h i)) e +
      C (A₂.ι A₂.s) * MvPolynomial.map O₂.subtype (δ e))
    (w : MvPolynomial σ F₂) (hw : Witness π₂ (A₂.ι A₂.s) a B w)
    (hface : ∀ i, face i w = 0) : w = 0 := by
  have hrel (A : Set I) (hA : R < Nat.card A) : ∃ q, G.Relation A q := by
    obtain ⟨q,hq⟩ := G.sparse_from_parameters g hg x hb hcount A hA
    exact G.normalize_relation hs hv hq
  have hid := P.certified_second_cube ρ G A' hπ hsurj hπ' hsurj' hν hν' hn hM hmD
    hy₀ hrel f hspan p hp ψ κ hκ hι hφ r hr hy (stable_table P ρ G horbit)
    u' hu' hm hm' U hc ha η hrow hvals hsize
  have hcmp := (valuation_guard O.subtype_injective hπ hν hm O₂.subtype_injective
    hπ₂ hν₂ hm₂ hmvals).mp hid
  have hne := optimal_ne_zero hν (G.chart.independent_coefficients hy₀ hmD hspan.le) hp
  have hne₂ : (cols (coefficients D f₂) p).det ≠ 0 := by
    intro heq
    rw [heq,← hz] at hfvals
    obtain ⟨a,ha⟩ := (hν 0 _).mp hfvals.ge
    exact hne (ha.trans (zero_mul _))
  exact motion_detected A₂ f₂ p hne₂ ht h h0 hint d hd (P.mask ρ O₂)
    (fun v hv => hcmp v (U.space_le hm₂ hc₂ hv)) a δ he hw hface

end WeightedCube.Table.Positions

end

/-!
# A nonzero residue independent of every noise variable

The input is a bounded-degree scalar polynomial normalized so that its
noisy evaluation has an integral lift with nonzero reduction. The residue
on each prescribed coordinate face is zero. Selecting a highest total
degree term in the noise and taking its scaled Hasse derivative produces
the required noise-independent polynomial witness.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Jet Passage

variable {σ E F L : Type*} [Field F] [Field L] {O : Subring L}
    {π : O →+* F} {s : L} {g : E → MvPolynomial σ L}
    {p : MvPolynomial E L} {P : MvPolynomial E (MvPolynomial σ O)}

/-- Reduction of all coefficients, keeping both displacement and noise. -/
def reduce (π : O →+* F) :
    MvPolynomial E (MvPolynomial σ O) →+* MvPolynomial E (MvPolynomial σ F) :=
  MvPolynomial.map (MvPolynomial.map π)

theorem extract_value
    (hv : MvPolynomial.map (MvPolynomial.map O.subtype) P = evaluate s g p)
    (d : E →₀ ℕ) :
    MvPolynomial.map (MvPolynomial.map O.subtype) (coeff d (expand P)) =
      evaluate s g (coeff d (taylor s p)) := by
  rw [← coeff_map,expand_map,hv,← evaluate_taylor,coeff_map]

theorem extract_residue (d : E →₀ ℕ)
    (hd : ∀ e ∈ (reduce π P).support, size e ≤ size d) :
    reduce π (coeff d (expand P)) = C (coeff d (reduce π P)) := by
  rw [reduce,← coeff_map,expand_map]
  exact top_coeff _ _ hd

theorem extracted_witness
    (hv : MvPolynomial.map (MvPolynomial.map O.subtype) P = evaluate s g p)
    {B : ℕ} (hp : p.totalDegree ≤ B)
    (d : E →₀ ℕ) (hd : ∀ e ∈ (reduce π P).support, size e ≤ size d) :
    Witness π s g B (coeff d (reduce π P)) :=
  ⟨coeff d (taylor s p), (hasse_degree p s d).trans hp,
    coeff d (expand P), extract_value hv d, extract_residue d hd⟩

/-- A strict drop on every coordinate face gives a witness with exactly the
same vanishing faces after differentiating at the chosen noise exponent. -/
theorem robust_witness [DecidableEq σ]
    (hv : MvPolynomial.map (MvPolynomial.map O.subtype) P = evaluate s g p)
    {B : ℕ} (hp : p.totalDegree ≤ B) (hres : reduce π P ≠ 0)
    (hface : ∀ i, MvPolynomial.map (face i) (reduce π P) = 0) :
    ∃ w, w ≠ 0 ∧ Witness π s g B w ∧ ∀ i, face i w = 0 := by
  obtain ⟨d,hd,hmax⟩ := exists_top hres
  refine ⟨_,hd,extracted_witness hv hp d hmax,?_⟩
  intro i
  rw [← coeff_map,hface,coeff_zero]

end WeightedCube.NoiseFree

end

/-!
# The Gauss minimum, normalization and coordinate faces

The ordered type Γ holds additive orders, including the order of zero.
The predicate Compares identifies order comparisons with divisibility
over the integral subring. This suffices to choose an attaining scalar,
normalize the test by that scalar and pass a strict comparison on every
face to an exact zero after reduction.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor

variable {σ E Γ F L : Type*} [LinearOrder Γ] [Field F] [Field L] {O : Subring L}
    {π : O →+* F} {s : L} {g : E → MvPolynomial σ L}
    {ν : L → Γ} {q : Γ} {p : MvPolynomial E L}
    {Q : MvPolynomial E (MvPolynomial σ L)}
    {P : MvPolynomial E (MvPolynomial σ O)}

/-- A coefficientwise lower bound in both sets of variables. -/
def Above (ν : L → Γ) (q : Γ) (Q : MvPolynomial E (MvPolynomial σ L)) : Prop :=
  ∀ d e, q ≤ ν (coeff e (coeff d Q))

/-- Every nonzero coefficient occurs in a finite list. -/
theorem finite_coefficients (Q : MvPolynomial E (MvPolynomial σ L)) :
    ∃ A : Finset L, ∀ x, x ∈ A ↔ x ≠ 0 ∧ ∃ d e, coeff e (coeff d Q) = x := by
  classical
  refine ⟨Q.support.biUnion (fun d => (coeff d Q).support.image
    (fun e => coeff e (coeff d Q))),?_⟩
  intro x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨d,_,hx⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨mem_support_iff.mp he,d,e,rfl⟩
  · rintro ⟨h,d,e,rfl⟩
    have hd : d ∈ Q.support := mem_support_iff.mpr fun he => h (by rw [he,coeff_zero])
    exact ⟨d,hd,Finset.mem_image.mpr ⟨e,mem_support_iff.mpr h,rfl⟩⟩

theorem exists_minimum (hq : q ≤ ν 0) (hQ : ¬ Above ν q Q) :
    ∃ c : L, c ≠ 0 ∧ ν c < q ∧ Above ν (ν c) Q ∧ ∃ d e, coeff e (coeff d Q) = c := by
  unfold Above at hQ
  push Not at hQ
  obtain ⟨d,e,hde⟩ := hQ
  obtain ⟨A,hA⟩ := finite_coefficients Q
  have hm : coeff e (coeff d Q) ∈ A := by
    apply (hA _).mpr
    refine ⟨?_,d,e,rfl⟩
    intro he
    rw [he] at hde
    exact (not_lt_of_ge hq) hde
  obtain ⟨c,hc,hmin⟩ := A.exists_min_image ν ⟨_,hm⟩
  have hl := lt_of_le_of_lt (hmin _ hm) hde
  refine ⟨c,((hA c).mp hc).1,hl,?_,((hA c).mp hc).2⟩
  intro a b
  by_cases h : coeff b (coeff a Q) = 0
  · rw [h]
    exact hl.le.trans hq
  · exact hmin _ ((hA _).mpr ⟨h,a,b,rfl⟩)

theorem lift_single (r : MvPolynomial σ L) (h : ∀ e, coeff e r ∈ O) :
    ∃ R : MvPolynomial σ O, MvPolynomial.map O.subtype R = r := by
  refine ⟨∑ e ∈ r.support, monomial e ⟨coeff e r,h e⟩,?_⟩
  rw [map_sum]
  simp only [map_monomial,Subring.subtype_apply]
  exact r.as_sum.symm

theorem lift_double (Q : MvPolynomial E (MvPolynomial σ L))
    (h : ∀ d e, coeff e (coeff d Q) ∈ O) :
    ∃ P : MvPolynomial E (MvPolynomial σ O),
      MvPolynomial.map (MvPolynomial.map O.subtype) P = Q := by
  choose r hr using fun d => lift_single (coeff d Q) (h d)
  refine ⟨∑ d ∈ Q.support, monomial d (r d),?_⟩
  rw [map_sum]
  simp only [map_monomial,hr]
  exact Q.as_sum.symm

theorem lift_minimum {c : L} (hν : Compares O.subtype ν)
    (hc : c ≠ 0) (h : Above ν (ν c) Q) :
    ∃ P : MvPolynomial E (MvPolynomial σ O),
      MvPolynomial.map (MvPolynomial.map O.subtype) P = C (C c⁻¹) * Q := by
  apply lift_double
  intro d e
  rw [coeff_C_mul,coeff_C_mul]
  obtain ⟨a,ha⟩ := (hν c _).mp (h d e)
  rw [ha,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  exact a.2

theorem normalized_coeff {c : L}
    (h : MvPolynomial.map (MvPolynomial.map O.subtype) P = C (C c⁻¹) * Q)
    (d : E →₀ ℕ) (e : σ →₀ ℕ) :
    O.subtype (coeff e (coeff d P)) = c⁻¹ * coeff e (coeff d Q) := by
  rw [← coeff_map,← coeff_map,h,coeff_C_mul,coeff_C_mul]

theorem reduction_ne (π : O →+* F) {c : L} (hc : c ≠ 0)
    (h : MvPolynomial.map (MvPolynomial.map O.subtype) P = C (C c⁻¹) * Q)
    {d : E →₀ ℕ} {e : σ →₀ ℕ} (hde : coeff e (coeff d Q) = c) :
    reduce π P ≠ 0 := by
  have he : coeff e (coeff d P) = 1 := by
    apply O.subtype_injective
    rw [normalized_coeff h,hde,inv_mul_cancel₀ hc,map_one]
  intro hz
  have ha := congrArg (fun u => coeff e (coeff d u)) hz
  simp only [reduce,coeff_map,he,map_one,coeff_zero] at ha
  exact one_ne_zero ha

theorem strict_reduces {c x : L} {a : O}
    (hν : Compares O.subtype ν) (hπ : ∀ b, π b ≠ 0 ↔ IsUnit b)
    (ha : O.subtype a = c⁻¹ * x) (hlt : ν c < ν x) (hc : c ≠ 0) : π a = 0 := by
  by_contra hne
  obtain ⟨b,hb⟩ := (hπ _).mp hne
  have hxab : x = c * O.subtype b.val := by
    rw [hb,ha,← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  apply (not_le_of_gt hlt)
  refine (hν x c).mpr ⟨(↑(b⁻¹) : O),?_⟩
  rw [hxab,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]

theorem strict_zero {c : L} (hν : Compares O.subtype ν) (hπ : ∀ b, π b ≠ 0 ↔ IsUnit b)
    (hc : c ≠ 0) (hlt : ν c < q)
    (h : MvPolynomial.map (MvPolynomial.map O.subtype) P = C (C c⁻¹) * Q)
    (hq : Above ν q Q) : reduce π P = 0 := by
  ext d e
  rw [reduce,coeff_map,coeff_map,coeff_zero,coeff_zero]
  exact strict_reduces hν hπ (normalized_coeff h d e) (hlt.trans_le (hq d e)) hc

end WeightedCube.NoiseFree

end

/-!
# From a strict drop on a chart to a robust witness

A scalar test lies above a fixed threshold on each chart with one
coordinate set to zero, yet falls below it on the full chart. This
gives an integral rescaling with nonzero reduction, and a highest-degree
Hasse derivative makes that reduction independent of all added noise.
The resulting polynomial is nonzero and vanishes on each coordinate face.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor

variable {σ E A A' F L Γ : Type*} [CommRing A] [CommRing A'] [Field F] [Field L]
    [LinearOrder Γ] [DecidableEq σ] {O : Subring L}

/-- A face specialization also defined over the integral ring. -/
def kill (i : σ) : MvPolynomial σ A →+* MvPolynomial σ A :=
  eval₂Hom C (fun j => if j = i then 0 else X j)

theorem kill_map (φ : A →+* A') (i : σ) (p : MvPolynomial σ A) :
    MvPolynomial.map φ (kill i p) = kill i (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [kill,eval₂Hom_C,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    simp only [kill,eval₂Hom_X']
    split <;> simp

theorem kill_outer (φ : A →+* A') (i : σ)
    (P : MvPolynomial E (MvPolynomial σ A)) :
    MvPolynomial.map (MvPolynomial.map φ) (MvPolynomial.map (kill i) P) =
      MvPolynomial.map (kill i) (MvPolynomial.map (MvPolynomial.map φ) P) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_map,coeff_map,kill_map,coeff_map,coeff_map]

theorem face_evaluate (i : σ) (s : L) (g : E → MvPolynomial σ L) (p : MvPolynomial E L) :
    MvPolynomial.map (face i) (evaluate s g p) = evaluate s (face i ∘ g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [evaluate,face,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp only [evaluate,face,eval₂Hom_X',map_add,map_mul,map_X,map_C,eval₂Hom_C,
      Function.comp_apply]

variable {π : O →+* F} {ν : L → Γ} {q : Γ} {c s : L}
    {g : E → MvPolynomial σ L} {p : MvPolynomial E L}
    {P : MvPolynomial E (MvPolynomial σ O)}

theorem strict_face_zero (hν : Compares O.subtype ν) (hπ : ∀ b, π b ≠ 0 ↔ IsUnit b)
    (hc : c ≠ 0) (hlt : ν c < q)
    (h : MvPolynomial.map (MvPolynomial.map O.subtype) P = C (C c⁻¹) * evaluate s g p)
    (i : σ) (hi : Above ν q (evaluate s (face i ∘ g) p)) :
    MvPolynomial.map (face i) (reduce π P) = 0 := by
  change MvPolynomial.map (kill i) (MvPolynomial.map (MvPolynomial.map π) P) = _
  rw [← kill_outer]
  apply strict_zero hν hπ hc hlt _ hi
  rw [kill_outer,h,map_mul,map_C]
  have hi' : kill i (C c⁻¹) = (C c⁻¹ : MvPolynomial σ L) := eval₂Hom_C _ _ _
  rw [hi',← face_evaluate]
  rfl

theorem witness_of_drop (hν : Compares O.subtype ν) (hπ : ∀ b, π b ≠ 0 ↔ IsUnit b)
    {B : ℕ} (hp : p.totalDegree ≤ B) (hq : q ≤ ν 0)
    (hdrop : ¬ Above ν q (evaluate s g p))
    (hfaces : ∀ i, Above ν q (evaluate s (face i ∘ g) p)) :
    ∃ w, w ≠ 0 ∧ Witness π s g B w ∧ ∀ i, face i w = 0 := by
  obtain ⟨c,hc,hlt,hmin,d,e,hde⟩ := exists_minimum hq hdrop
  obtain ⟨P,hP⟩ := lift_minimum hν hc hmin
  have he : MvPolynomial.map (MvPolynomial.map O.subtype) P =
      evaluate s g (C c⁻¹ * p) := by
    rw [hP,map_mul,evaluate,eval₂Hom_C,RingHom.comp_apply]
  have hd : (C c⁻¹ * p).totalDegree ≤ B :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hp)
  exact robust_witness he hd (reduction_ne π hc hP hde)
    (fun i => strict_face_zero hν hπ hc hlt hP i (hfaces i))

end WeightedCube.NoiseFree

end

/-!
# Removing the raw coordinates after differentiating

The raw coordinates do not depend on the internal displacement. They
remain in the test while a largest surviving noise term is selected.
Only after taking the corresponding Hasse derivative do we set their
noise to zero and absorb their values into the scalar coefficients.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.NoiseFree

open MvPolynomial Minor

variable {E T σ A A' F L Γ : Type*} [CommRing A] [CommRing A'] [Field L]
    [Field F] [LinearOrder Γ] {O : Subring L}

def appendRaw (g : E → MvPolynomial σ L) (r : T → L) : E ⊕ T → MvPolynomial σ L :=
  Sum.elim g (C ∘ r)

def freeze (r : T → L) : MvPolynomial (E ⊕ T) L →+* MvPolynomial E L :=
  eval₂Hom C (Sum.elim X (C ∘ r))

def dropRaw : MvPolynomial (E ⊕ T) A →+* MvPolynomial E A :=
  eval₂Hom C (Sum.elim X (fun _ => 0))

theorem dropRaw_map (φ : A →+* A') (p : MvPolynomial (E ⊕ T) A) :
    MvPolynomial.map φ (dropRaw p) = dropRaw (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [dropRaw,eval₂Hom_C,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X]
    cases i <;> simp [dropRaw]

theorem dropRaw_evaluate (s : L) (g : E → MvPolynomial σ L) (r : T → L)
    (p : MvPolynomial (E ⊕ T) L) :
    dropRaw (evaluate s (appendRaw g r) p) = evaluate s g (freeze r p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [dropRaw,evaluate,freeze,eval₂Hom_C,RingHom.comp_apply]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    cases i <;> simp [appendRaw,dropRaw,evaluate,freeze,eval₂Hom_X']

theorem freeze_degree (r : T → L) (p : MvPolynomial (E ⊕ T) L) :
    (freeze r p).totalDegree ≤ p.totalDegree := by
  let a : E ⊕ T → MvPolynomial E L := Sum.elim X (C ∘ r)
  have ha (i : E ⊕ T) : (a i).totalDegree ≤ 1 := by
    cases i <;> simp [a]
  have h := Weighted.Count.degree_subst a ha p le_rfl
  rw [one_mul,aeval_eq_eval₂Hom] at h
  exact h

variable {π : O →+* F} {ν : L → Γ} {q : Γ} {s : L}
    {g : E → MvPolynomial σ L} {r : T → L} {p : MvPolynomial (E ⊕ T) L} {B : ℕ}

theorem Witness.remove_raw {w : MvPolynomial σ F}
    (hw : Witness π s (appendRaw g r) B w) : Witness π s g B w := by
  obtain ⟨f,hf,P,hP,hr⟩ := hw
  refine ⟨freeze r f,(freeze_degree r f).trans hf,dropRaw P,?_,?_⟩
  · rw [dropRaw_map,hP,dropRaw_evaluate]
  · rw [dropRaw_map,hr,dropRaw,eval₂Hom_C]

end WeightedCube.NoiseFree

end
