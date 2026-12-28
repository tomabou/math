import WeightedEdmonds.Cube.Points

/-!
# Transferring the two true minor lists

Equal values on the finite polynomial probes preserve every first
minor and every second minor, including minors that vanish. The common
clearing factor is nonzero at both points, so it cancels in the value
group.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Table NoiseFree Jet Minor Passage Carrier
open scoped Classical
attribute [local instance] testFinite

variable {α σ I T K L L' Γ : Type} [Field K] [Field L] [Field L'] [Fintype I]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation L Γ} {u' : Valuation L' Γ}
    {P : Positions I α} {ρ : α → Option σ} {M D : ℕ}
    [DecidableEq (Index I D)] {f : T → MvPolynomial I K} {p : Index I D → T}
    {s : K} {B n : ℕ} {A : Chart I K u.integer} {A' : Chart I K u'.integer}

def Agrees (u : Valuation L Γ) (u' : Valuation L' Γ)
    (A : Chart I K u.integer) (A' : Chart I K u'.integer)
    (S : Set (MvPolynomial I K)) : Prop :=
  ∀ a ∈ S, u (eval₂Hom A.ι A.y a) = u' (eval₂Hom A'.ι A'.y a)

omit [Fintype I] [DecidableEq (Index I D)] in
theorem same_intro {E : Type} [Fintype E]
    (d : DecidableEq (supportSet E B))
    (u : Valuation L Γ) (u' : Valuation L' Γ) (a : L) (a' : L')
    (g : E → MvPolynomial σ L) (g' : E → MvPolynomial σ L')
    (he : letI := d
          ∀ q, u (Slots.minor (Slots.monomials a g B) q).det =
            u' (Slots.minor (Slots.monomials a' g' B) q).det) :
    Slots.Same (Valued.ord u) (Valued.ord u') a a' g g' B := by
  have hd : d = Table.Positions.testEq E B := Subsingleton.elim _ _
  subst d
  intro q
  exact congrArg OrderDual.toDual (he q)

namespace Agrees

variable (h : Agrees u u' A A' (targets P ρ f p s B n))

include h in
theorem first (q : Index I D → T) :
    u (cols (coefficients D (center A.ι A.y ∘ f)) q).det =
      u' (cols (coefficients D (center A'.ι A'.y ∘ f)) q).det := by
  rw [← jet_eval,← jet_eval]
  exact h _ (first_mem P ρ f p s B n q)

include h in
theorem optimal (hp : Optimal (Valued.ord u) (coefficients D (center A.ι A.y ∘ f)) p) :
    Optimal (Valued.ord u') (coefficients D (center A'.ι A'.y ∘ f)) p := by
  intro q
  simpa only [Valued.ord,h.first] using hp q

include h in
theorem second (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hd : ∀ t, (f t).totalDegree ≤ M)
    (hp : (cols (coefficients D (center A.ι A.y ∘ f)) p).det ≠ 0) :
    Slots.Same (Valued.ord u) (Valued.ord u') (A.ι s) (A'.ι s)
      (generators (P.mask ρ u.integer) (augmented A.y (center A.ι A.y ∘ f) p))
      (generators (P.mask ρ u'.integer) (augmented A'.y (center A'.ι A'.y ∘ f) p)) B := by
  have hv := h _ (first_mem P ρ f p s B n p)
  have hu : eval₂Hom A.ι A.y (jet f p).det ≠ 0 := by rw [jet_eval]; exact hp
  have hpos := u.pos_iff.mpr hu
  have hu' := u'.pos_iff.mp (hpos.trans_eq hv)
  apply same_intro (inferInstanceAs (DecidableEq (Tests I D B)))
  intro q
  have hx : u (eval₂Hom A.ι A.y (minor P ρ f p s B q).det) =
      u' (eval₂Hom A'.ι A'.y (minor P ρ f p s B q).det) := by
    rcases second_mem P ρ f p s B n hn he hd q with hm | hm
    · exact h _ hm
    · rw [hm,map_zero,map_zero,map_zero,map_zero]
  rw [minor_eval P ρ f p s B _ _ u.integer hu,minor_eval P ρ f p s B _ _ u'.integer hu',
    map_mul,map_mul,map_pow,map_pow,← hv] at hx
  exact mul_left_cancel₀ (pow_ne_zero _ hpos.ne') hx

include h in
theorem tests (hd : ∀ t, (f t).totalDegree ≤ M)
    (ht : ∀ t, eval₂Hom A.ι A.y (f t) ∈ u.integer) (t : T) :
    center A'.ι A'.y (f t) ∈ A'.layer M := by
  apply A'.test_mem
  refine ⟨hd t,?_⟩
  rw [Valuation.mem_integer_iff,← h _ (frame_mem P ρ f p s B n t)]
  exact ht t

end Agrees

end WeightedCube.Probe

end

/-!
# Size and degree of the probe family

The upper bounds below use just the ambient dimension, the size of the
retained label set, the jet and test orders and the mask degree. There
is no dependence on the choice of the scalar frame or on its values.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Jet Carrier
open scoped Classical
attribute [local instance] testFinite

def mons (N d : ℕ) := (N+d).choose d

theorem mons_positive (N d : ℕ) : 0 < mons N d := Nat.choose_pos (Nat.le_add_left ..)

theorem mons_mono {N N' : ℕ} (d : ℕ) (h : N ≤ N') : mons N d ≤ mons N' d :=
  Nat.choose_le_choose _ (Nat.add_le_add_right h _)

theorem card_tests (I : Type) [Fintype I] (B : ℕ) :
    Fintype.card (supportSet I B) = mons (Fintype.card I) B := by
  rw [← Module.finrank_eq_card_basis (testBasis ℚ I B),Weighted.Count.finrank_total]
  rfl

def costSize (N V D M B n : ℕ) : ℕ :=
  let J := mons N D
  countBound (mons N M) (J - 1) (mons J B) (mons J (B*n) * mons V (B*n))

def costDegree (N D M B : ℕ) : ℕ :=
  let J := mons N D
  degreeBound (J - 1) (mons J B) M B

variable {I σ : Type} [Fintype I] [Fintype σ]

omit [Fintype σ] in
theorem atoms_le (I : Type) [Fintype I] (D : ℕ) :
    Fintype.card (Atom I D) ≤ mons (Fintype.card I) D := by
  unfold Atom
  rw [Fintype.card_option]
  exact Index.card I D

omit [Fintype σ] in
theorem tests_le (I : Type) [Fintype I] (D B : ℕ) :
    Fintype.card (Tests I D B) ≤ mons (mons (Fintype.card I) D) B := by
  unfold Tests
  rw [card_tests]
  exact mons_mono _ (atoms_le _ _)

theorem address_le (D B n V : ℕ) (h : Fintype.card σ ≤ V) :
    Fintype.card (Address σ I D B n) ≤
      mons (mons (Fintype.card I) D) (B*n) * mons V (B*n) := by
  unfold Address
  rw [Fintype.card_prod,card_tests,card_tests]
  exact Nat.mul_le_mul (mons_mono _ (atoms_le _ _)) (mons_mono _ h)

theorem cost_size (D M B n V : ℕ) (h : Fintype.card σ ≤ V) :
    countBound (Fintype.card (supportSet I M)) (Fintype.card (Index I D))
      (Fintype.card (Tests I D B)) (Fintype.card (Address σ I D B n)) ≤
      costSize (Fintype.card I) V D M B n := by
  rw [card_tests]
  have hj : Fintype.card (Index I D) ≤ mons (Fintype.card I) D - 1 := Index.bound le_rfl D
  apply Nat.add_le_add
  · exact Nat.add_le_add le_rfl (Nat.pow_le_pow_right (mons_positive _ _) hj)
  · exact (Nat.pow_le_pow_left (address_le (I := I) D B n V h) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (mons_positive _ _) (mons_positive _ _)) (tests_le I D B))

omit [Fintype σ] in
theorem cost_degree (I : Type) [Fintype I] (D M B : ℕ) :
    degreeBound (Fintype.card (Index I D)) (Fintype.card (Tests I D B)) M B ≤
      costDegree (Fintype.card I) D M B := by
  have hj : Fintype.card (Index I D) ≤ mons (Fintype.card I) D - 1 := Index.bound le_rfl D
  have hx := Nat.mul_le_mul_right (M-1) hj
  exact max_le_max (max_le_max le_rfl hx)
    (Nat.mul_le_mul (tests_le I D B) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hx 1)))

end WeightedCube.Probe

end

/-!
# Equality of scalar values on the generic shift

The shifted tests have the same integral lattice in each degree.
Normalizing one scalar test at a time and specializing the displacement
to zero gives equality of values, including for the high-degree probes.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss Table Jet Jet.Action

variable {K Γ k L I α σ : Type} [Field K] [Field k] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation L Γ}
    (r : Data u k) [Fintype I] (P : Positions I α) (ρ : α → Option σ)
    (G : Gauss I K u.integer)

theorem shifted_value (hs : G.s ≠ 0) (hv : G.SameValues)
    (ht : ∀ M, NoiseBound G (P.family ρ K) M) (p : MvPolynomial I K) :
    u (eval₂Hom G.ι G.y p) =
      extVal r σ (eval₂Hom (shifted r P ρ G.chart).ι (shifted r P ρ G.chart).y p) := by
  by_cases hp : p = 0
  · rw [hp,map_zero,map_zero,map_zero,map_zero]
  apply le_antisymm
  · change u (eval₂Hom G.chart.ι G.chart.y p) ≤ _
    rw [shifted_eval,map_incl,← observation_zero P ρ G.chart]
    exact coeff_le _ _ _
  · obtain ⟨a,h⟩ := hv _ (G.faithful hs hv p hp)
    have hunit : u (G.ι a * eval₂Hom G.ι G.y p) = 1 := by
      obtain ⟨x,hx,h⟩ := h
      rw [h]
      exact (isUnit_iff x).mp hx
    rw [map_mul] at hunit
    have ha : 0 < u (G.ι a) := by
      exact u.pos_iff.mpr (left_ne_zero_of_mul h.ne_zero)
    have hA := shifted_integral r P ρ G.chart
      (stable_table P ρ G (ht (C a * p).totalDegree)) (C a * p) le_rfl
    simp only [Valuation.mem_integer_iff,map_mul,eval₂Hom_C] at hA
    have he : extVal r σ ((shifted r P ρ G.chart).ι a) = u (G.ι a) :=
      map_const r σ _
    rw [he] at hA
    exact (mul_le_mul_iff_of_pos_left ha).mp ((hA.mpr hunit.le).trans_eq hunit.symm)

theorem shifted_point_integral (hg : ∀ i, G.y i ∈ u.integer)
    (ht : ∀ M, NoiseBound G (P.family ρ K) M) (i : I) :
    (shifted r P ρ G.chart).y i ∈ (extVal r σ).integer := by
  have h := shifted_integral r P ρ G.chart (stable_table P ρ G (ht 1))
    (X i) (totalDegree_X _).le
  rw [eval₂Hom_X',eval₂Hom_X'] at h
  exact h.mpr (hg i)

variable {u₀ : Valuation K Γ} (r₀ : Data u₀ k) {U T : Type}
    [Fintype T] [DecidableEq T] {M : ℕ}
    (b : Module.Basis T K (restrictTotalDegree I K M))
    (Y : I → MvPolynomial U K) (e : T → U ⊕ I →₀ ℕ) {s : K}

theorem shifted_span (hs : s ≠ 0) (h : Wins u₀ b Y s e)
    (ht : NoiseBound (observed r₀ Y s) (P.family ρ K) M) :
    let A := shifted (data r₀ (U ⊕ I)) P ρ (observed r₀ Y s).chart
    A.layer M = Submodule.span (extVal (data r₀ (U ⊕ I)) σ).integer
      (Set.range (rows b Y e s A)) := by
  intro A
  apply rows_span b Y e _ hs h
  · intro p hp
    exact (shifted_integral _ P ρ _ (stable_table P ρ _ ht) p hp).trans
      (integral_test r₀ Y s p)
  · intro c hc
    change const σ ((observed r₀ Y s).ι c) ∈ _
    rw [Valuation.mem_integer_iff,map_const,scalar,map_const]
    exact hc

end WeightedCube.Vars

end

/-!
# Recovering the certificate from the finite probe list

The first inverse is selected on the reference chart. The same
selection works on the auxiliary shifted chart because every scalar
value is preserved there. The second list is recovered on both the
shifted and comparison chart by polynomial tests only.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Weighted.Gauss Table NoiseFree Jet Jet.Action Minor Passage Vars
open scoped Classical

variable {α σ I T Ξ K F L F₂ L₂ Γ : Type}
    [Field K] [Field F] [Field L] [Field F₂] [Field L₂]
    [Fintype I] [Fintype σ] [Fintype T] [Fintype Ξ]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation L Γ} {u₂ : Valuation L₂ Γ}
    (r : Data u F) (r₂ : Data u₂ F₂)
    (P : Positions I α) (ρ : α → Option σ) {M D B n R d : ℕ}
    [DecidableEq (Index I D)] (G : Gauss I K u.integer) (A₂ : Chart I K u₂.integer)
    (f : T → MvPolynomial I K) (p : Index I D → T)

theorem combine (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hi : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M) (hm : D ≤ M)
    (hy : ∀ i, G.y i ∈ u.integer) (hs : G.s ≠ 0) (hv : G.SameValues)
    (g : I → MvPolynomial Ξ K) (hg : ∀ i, (g i).totalDegree ≤ d) (x : Ξ → L)
    (hb : ∀ i, eval₂Hom G.ι x (g i) = G.b i)
    (hcount : (Fintype.card Ξ + d * (R+1)).choose (d * (R+1)) < 2 ^ (R+1))
    (ht : ∀ m, NoiseBound G (P.family ρ K) m)
    (hf : ∀ t, G.chart.Test M (f t))
    (hspan : G.chart.layer M = Submodule.span u.integer (Set.range (center G.ι G.y ∘ f)))
    (hspan' : let A := shifted r P ρ G.chart
              A.layer M = Submodule.span (extVal r σ).integer (Set.range (center A.ι A.y ∘ f)))
    (hp : Optimal (Valued.ord u) (coefficients D (center G.ι G.y ∘ f)) p)
    (hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ)
    (hs₂ : A₂.s = G.s)
    (h : Agrees u u₂ G.chart A₂ (targets P ρ f p G.s B n)) :
    Nonempty (Positions.Evidence P ρ A₂ r₂.red (Valued.ord u₂) D M B) := by
  let A := shifted r P ρ G.chart
  let w := extVal r σ
  have ha : Agrees u w G.chart A (targets P ρ f p G.s B n) :=
    fun a _ => shifted_value r P ρ G hs hv ht a
  have hd (t : T) := (hf t).1
  have hdet := optimal_ne_zero (order_compares u)
    (G.chart.independent_coefficients hy hm hspan.le) hp
  have h₁ := ha.second hn he hd hdet
  have h₂ := h.second hn he hd hdet
  have hg' := shifted_point_integral r P ρ G hy ht
  have hu := A.inverse_list (order_compares w) hg' hm (center A.ι A.y ∘ f) hspan' p
    (ha.optimal hp)
  refine Positions.Sampled.realize {
    T := T
    Ξ := Ξ
    F := F
    F' := RF σ F
    L := L
    L' := RF σ L
    O := u.integer
    O' := w.integer
    ν := Valued.ord u
    ν' := Valued.ord w
    R := R
    u := d
    π := r.red
    π' := (data r σ).red
    G := G
    A' := A
    hπ := red_unit r
    hsurj := r.onto
    hπ' := red_unit _
    hsurj' := (data r σ).onto
    hν := order_compares _
    hν' := order_compares _
    hn := hi
    hM := hM
    hmD := hm
    hy₀ := hy
    hs := hs
    hv := hv
    g := g
    hg := hg
    x := x
    hb := hb
    hcount := hcount
    f := center G.ι G.y ∘ f
    hspan := hspan
    p := p
    hp := hp
    ψ := const σ
    κ := integralConst r σ
    hκ := const_val r σ
    hι := rfl
    hφ := const_red r σ
    r := varInt r σ
    hr := funext (var_red r σ)
    hy := shifted_point r P ρ G.chart
    horbit := ht _
    u' := augmented A.y (center A.ι A.y ∘ f) p
    hu' := hu
    hsize := hsize
    hπ₂ := red_unit _
    hν₂ := order_compares _
    hs₂ := hs₂.symm ▸ hs
    f₂ := center A₂.ι A₂.y ∘ f
    ht := h.tests hd (fun t => (hf t).2)
    hfvals := congrArg OrderDual.toDual (h.first p)
    hz := congrArg OrderDual.toDual (u.map_zero.trans u₂.map_zero.symm)
    first := h₁
    second := by rw [hs₂]; exact h₂ }

end WeightedCube.Probe

end

/-!
# A finite bounded list for any comparison point

Choose a maximizing frame of the scalar tests and then a maximizing
jet minor on the reference. A single finite set of tests suffices for
all subsequent comparison points. Its size and degree are independent
of their free sets.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Weighted.Gauss Table NoiseFree Jet Jet.Action Minor Passage Vars Carrier
open scoped Classical
attribute [local instance] testFinite

variable {α σ I U K k Γ : Type} [Field K] [Field k] [Fintype I] [Fintype σ]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ}
    (r : Data u k) (P : Positions I α) (ρ : α → Option σ)
    (Y : I → MvPolynomial U K) {M D B n R d V : ℕ} {s : K}

def Gives (r : Data u k) (P : Positions I α) (ρ : α → Option σ)
    (Y : I → MvPolynomial U K) (s : K) (D M B : ℕ) (S : Set (MvPolynomial I K)) : Prop :=
  ∀ Z : I → MvPolynomial U K,
    (∀ a ∈ S, norm u (aeval (noisy Z s) a) = norm u (aeval (noisy Y s) a)) →
    Nonempty (Positions.Evidence P ρ (observed r Z s).chart (data r (U ⊕ I)).red
      (Valued.ord (extVal r (U ⊕ I))) D M B)

theorem choose_targets (hn : 1 ≤ n) (he : ∀ i, size (P.e i) ≤ n)
    (hi : 1 ≤ Fintype.card I) (hM : Fintype.card I ^ D ≤ M) (hm : D ≤ M)
    (hs : s ≠ 0) (hy : ∀ i, (observed r Y s).y i ∈ (extVal r (U ⊕ I)).integer)
    (hmodel : Presentation Y d R)
    (ht : ∀ m, NoiseBound (observed r Y s) (P.family ρ K) m)
    (hsize : (2+(R+D).choose D)^B < 2 ^ Fintype.card σ) (hV : Fintype.card σ ≤ V) :
    ∃ S : Set (MvPolynomial I K), S.Finite ∧
      S.ncard ≤ costSize (Fintype.card I) V D M B n ∧
      (∀ a ∈ S, a.totalDegree ≤ costDegree (Fintype.card I) D M B) ∧
      Gives r P ρ Y s D M B S := by
  obtain @⟨Ξ,fξ,g,x,hg,hb,hcount⟩ := hmodel
  let b := testBasis K I M
  let G := observed r Y s
  let w := extVal r (U ⊕ I)
  obtain ⟨e,_,hw⟩ := attain_minor u b Y hs
  let f (t : supportSet I M) := (frame b Y e s t).val
  have hd (t) : (f t).totalDegree ≤ M :=
    (mem_restrictTotalDegree _ _ _).mp (frame b Y e s t).property
  have hf (t) : G.chart.Test M (f t) :=
    ⟨hd t,(integral_test r Y s _).mpr (frame_integral b Y e hs hw t)⟩
  have hspan : G.chart.layer M = Submodule.span w.integer (Set.range (center G.ι G.y ∘ f)) :=
    observed_span r b Y e hs hw
  obtain ⟨p,hp⟩ := exists_optimal (Valued.ord w) _
    (G.chart.independent_coefficients hy hm hspan.le)
  refine ⟨targets P ρ f p s B n,targets_finite ..,
    (targets_size ..).trans (cost_size D M B n V hV),
    fun a ha => (targets_degree P ρ f p s B n hn he hd a ha).trans (cost_degree I D M B),?_⟩
  intro Z hz
  have hx (i) : eval₂Hom G.ι x (g i) = G.b i := by
    unfold G
    rw [scalar,hb,Vars.center]
  refine combine (data r _) (data r _) P ρ G (observed r Z s).chart f p hn he hi hM hm
    hy hs (same_values r Y s) g hg x hx hcount ht hf hspan
    (shifted_span P ρ r b Y e hs hw (ht _)) hp hsize rfl ?_
  intro a ha
  exact (observed_norm r Y s a).trans
    ((hz a ha).symm.trans (observed_norm r Z s a).symm)

end WeightedCube.Probe

end

/-!
# Integral substitution for extra free labels

Free labels may specialize to arbitrary integral polynomials in the
internal displacement variables. The independent noise block remains
free and unchanged. Thus the lower bound on the enlarged chart gives
the exact lifted polynomial required in the transport argument.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial Weighted.Gauss Jet Jet.Action Table

variable {I U σ K L A C₀ A' Γ : Type} [CommRing A] [CommRing C₀] [CommRing A']
    [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {O : Subring L}

def move (ι : A →+* C₀) (x : U → MvPolynomial σ C₀) :
    MvPolynomial (U ⊕ I) A →+* MvPolynomial σ (MvPolynomial I C₀) :=
  eval₂Hom (C.comp (C.comp ι)) (Sum.elim (MvPolynomial.map C ∘ x) (C ∘ X))

theorem move_left (ι : A →+* C₀) (x : U → MvPolynomial σ C₀) (p : MvPolynomial U A) :
    move (I := I) ι x (rename Sum.inl p) =
      MvPolynomial.map C (eval₂Hom (C.comp ι) x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [move,rename_C,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,rename_X,move,eval₂Hom_X',eval₂Hom_X']
    rfl

theorem move_coeff (ι : A →+* C₀) (x : U → MvPolynomial σ C₀)
    (ψ : C₀ →+* A') (p : MvPolynomial (U ⊕ I) A) :
    MvPolynomial.map (MvPolynomial.map ψ) (move ι x p) =
      move (ψ.comp ι) (MvPolynomial.map ψ ∘ x) p := by
  have he : (MvPolynomial.map (σ := I) ψ).comp C = C.comp ψ :=
    RingHom.ext fun _ => map_C _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp only [move,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,move,move,eval₂Hom_X',eval₂Hom_X']
    cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,map_map,he,map_C,map_X]

theorem move_map (ι : C₀ →+* A') (x : U → MvPolynomial σ A') (ψ : A →+* C₀)
    (p : MvPolynomial (U ⊕ I) A) :
    move ι x (MvPolynomial.map ψ p) = move (ι.comp ψ) x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [move,eval₂Hom_C,RingHom.comp_apply,map_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,map_X,move,move,eval₂Hom_X',eval₂Hom_X']

variable [Fintype I] {u : Valuation K Γ} (G : Gauss I K O)
    (T : Matrix I I (MvPolynomial σ K)) (Y : I → MvPolynomial U K)

theorem move_noisy (x : U → MvPolynomial σ L)
    (hx : eval₂Hom (C.comp G.ι) x ∘ Y =
      (T.map (MvPolynomial.map G.ι)).mulVec (C ∘ G.b))
    (p : MvPolynomial I K) :
    move G.ι x (aeval (noisy Y G.s) p) =
      chartNoise G (T.map (MvPolynomial.map G.ι)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,MvPolynomial.algebraMap_eq,move,eval₂Hom_C,chartNoise,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,aeval_X,noisy,map_add,move_left,map_mul,
      show eval₂Hom (C.comp G.ι) x (Y i) = _ from congrFun hx i,
      chartNoise,eval₂Hom_X',move,eval₂Hom_C,eval₂Hom_X']
    simp only [Matrix.mulVec,dotProduct,Function.comp_apply,map_sum,map_mul,map_C,
      RingHom.comp_apply,Sum.elim_inr]

theorem move_bound (κ : u.integer →+* O)
    (hκ : O.subtype.comp κ = G.ι.comp u.integer.subtype)
    (x : U → MvPolynomial σ O)
    (hx : eval₂Hom (C.comp G.ι) (MvPolynomial.map O.subtype ∘ x) ∘ Y =
      (T.map (MvPolynomial.map G.ι)).mulVec (C ∘ G.b))
    (h : ∀ p, eval₂Hom G.ι G.y p ∈ O → norm u (aeval (noisy Y G.s) p) ≤ 1) (M : ℕ) :
    NoiseBound G T M := by
  intro p hp
  obtain ⟨a,ha⟩ := lift (h p hp.2)
  refine ⟨move κ x a,?_⟩
  rw [move_coeff,hκ,← move_map,ha,move_noisy _ _ _ _ hx]

end WeightedCube.Probe

end

/-!
# The coefficient-only table and its internal orbit

The table indexed by T can be read from the ambient box by extending
each exponent by zero. At every center its orbit under the polynomial
translation matrix is the coefficient table of the displaced point.
Both identities hold over a general coefficient ring.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table

variable {Ω σ L L' : Type} [DecidableEq Ω] [CommRing L] [CommRing L']
    (T R : Finset Ω) (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L)

def table (i : Rows T n) : L :=
  coeff ((Positions.box T n).e i) (localize (label T) b p)

def pureRows := table T n (point (active R) b) (MvPolynomial.map C p)

theorem localize_label :
    rename (Subtype.val : T → Ω) (localize (label T) b p) = localize (active T) b p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [localize,eval₂Hom_C,rename_C,localize,eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,localize,eval₂Hom_X',localize,eval₂Hom_X',
      active_point,point,map_add,rename_C]
    by_cases hi : i ∈ T
    · rw [if_pos hi,fill,label_of_mem _ hi]
      simp
    · simp [fill,label,hi]

theorem pureRows_eq :
    pureRows T R n b p = samples T R n b p ∘ Sum.inl := by
  funext i
  change coeff ((Positions.box T n).e i) (localize (label T) _ _) =
    coeff (exponent T n i) (localize (active T) (point (active R) b) (MvPolynomial.map C p))
  rw [← localize_label T,exponent,coeff_rename_mapDomain _ Subtype.val_injective]

theorem map_table (φ : L →+* L') :
    φ ∘ table T n b p = table T n (φ ∘ b) (MvPolynomial.map φ p) := by
  funext i
  rw [Function.comp_apply,table,← coeff_map,map_localize,table]

theorem map_pureRows (φ : MvPolynomial Ω L →+* L') :
    φ ∘ pureRows T R n b p =
      table T n (φ ∘ point (active R) b) (MvPolynomial.map (φ.comp C) p) := by
  rw [pureRows,map_table,map_map]

theorem localize_internal (ρ : T → Option σ) :
    localize (label T) (internal (label T) ρ b) (MvPolynomial.map C p) =
      shift (fill ρ X) (MvPolynomial.map C (localize (label T) b p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C,localize,eval₂Hom_C,shift_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,map_mul,hp,map_X,localize,eval₂Hom_X',
      localize,eval₂Hom_X',point,point,internal]
    cases h : label T i with
    | none => simp [fill,h]
    | some j =>
      simp only [fill,h,map_add,map_C,map_X,shift_C]
      rw [shift,eval₂Hom_X']
      simp only [fill]
      abel_nf

theorem table_orbit [Nontrivial L] (ρ : T → Option σ) (hp : Bounded n p) :
    table T n (internal (label T) ρ b) (MvPolynomial.map C p) =
      ((Positions.box T n).family ρ L).mulVec (C ∘ table T n b p) := by
  let P := Positions.box T n
  let Z := MvPolynomial.map (C : L →+* MvPolynomial σ L) (localize (label T) b p)
  have h : ∀ a ∈ Z.support, ∃ i, P.e i = a := by
    intro a ha
    apply Positions.box_includes n
    exact fun i => (monomial_le_degreeOf i ha).trans
      (((hp.local _ (label_distinct T) b).map (C : L →+* MvPolynomial σ L)) i)
  have he : C ∘ table T n b p = (fun i => coeff (P.e i) Z) := by
    funext i
    rw [Function.comp_apply,table]
    exact (coeff_map _ _ _).symm
  funext i
  rw [table,localize_internal,Positions.family,he,← Positions.coeff_shift,
    Positions.encode_of_support _ _ h]

end WeightedCube.Carrier

end

/-!
# A specialization of the enlarged table

The internal translation adds fresh variables on top of all old free
coordinates, including those already among the table labels. It is an
integral specialization of the reference enlarged by those labels.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Table

variable {Ω σ A L K : Type} [DecidableEq Ω] [CommRing A] [CommRing K] [CommRing L]
    (T R : Finset Ω) (ρ : T → Option σ) (n : ℕ) (b : Ω → K) (p : MvPolynomial Ω K)

def extra (x : Ω → A) (i : Ω) : MvPolynomial σ A :=
  C (if i ∈ R then x i else 0) + fill (label T) (fill ρ X) i

theorem extra_map (φ : A →+* L) (x : Ω → A) :
    MvPolynomial.map φ ∘ extra T R ρ x = extra T R ρ (φ ∘ x) := by
  funext i
  simp only [Function.comp_apply,extra,map_add,map_C,fill]
  cases label T i with
  | none => split <;> simp
  | some j => cases h : ρ j <;> split <;> simp [h]

variable (φ : MvPolynomial Ω K →+* L)

theorem extra_point :
    eval₂Hom (C.comp (φ.comp C)) (extra T R ρ (φ ∘ X)) ∘ point (active (R ∪ T)) b =
      internal (label T) ρ (φ ∘ point (active R) b) := by
  funext i
  rw [Function.comp_apply,active_point,map_add,eval₂Hom_C,internal,Function.comp_apply,
    active_point,map_add,map_add]
  simp only [RingHom.comp_apply]
  by_cases hi : i ∈ R
  · rw [if_pos (Finset.mem_union_left _ hi),if_pos hi,eval₂Hom_X',extra,if_pos hi,add_assoc]
    rfl
  · rw [if_neg hi,map_zero,map_zero,add_zero]
    by_cases ht : i ∈ T
    · rw [if_pos (Finset.mem_union_right _ ht),eval₂Hom_X',extra,if_neg hi,map_zero,zero_add]
    · simp [hi,ht,fill,label]

theorem extra_orbit [Nontrivial L] (hp : Bounded n p) :
    eval₂Hom (C.comp (φ.comp C)) (extra T R ρ (φ ∘ X)) ∘ pureRows T (R ∪ T) n b p =
      ((Positions.box T n).family ρ L).mulVec (C ∘ (φ ∘ pureRows T R n b p)) := by
  let ψ := eval₂Hom (C.comp (φ.comp C)) (extra T R ρ (φ ∘ X))
  have hc : ψ.comp C = C.comp (φ.comp C) := RingHom.ext fun a => eval₂Hom_C _ _ a
  rw [map_pureRows,map_pureRows,extra_point,hc,← map_map,table_orbit _ _ _ _ _ (hp.map _)]

end WeightedCube.Carrier

end

/-!
# Orbit stability from one checked enlargement

Adjoin all table labels to the reference chart. A specialization sends
the free coordinates to the original free variables plus the desired
internal displacements. This proves the full orbit condition used by
the second cube for all test orders.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table Jet Jet.Action

variable {Ω σ I K Γ k : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) {s : K}

def freeMap (Ω I K : Type) [Field K] :
    MvPolynomial Ω K →+* Vars.RF (Ω ⊕ I) K :=
  (Vars.incl _).comp (rename Sum.inl).toRingHom

theorem freeMap_C :
    (freeMap Ω I K).comp C = Vars.const (Ω ⊕ I) := by
  apply RingHom.ext
  intro a
  change Vars.incl _ (rename Sum.inl (C a)) = _
  rw [rename_C]
  rfl

def oldVariable (Ω I : Type) (i : Ω) : (Vars.extVal r (Ω ⊕ I)).integer :=
  Vars.varInt r _ (.inl i)

theorem oldVariable_map :
    (Vars.extVal r (Ω ⊕ I)).integer.subtype ∘ oldVariable r Ω I =
      freeMap Ω I K ∘ X := by
  funext i
  change (Vars.varInt r (Ω ⊕ I) (.inl i)).val = Vars.incl _ (rename Sum.inl (X i))
  rw [Vars.var_val,rename_X]

theorem observed_integral (Y : I → MvPolynomial Ω K)
    (hy : ∀ i, norm u (Y i) ≤ 1) (hs : u s ≤ 1) (i : I) :
    (Vars.observed r Y s).y i ∈ (Vars.extVal r _).integer := by
  rw [Vars.observation,noisy,map_add,map_mul]
  apply Subring.add_mem
  · rw [Valuation.mem_integer_iff,Vars.map_incl]
    obtain ⟨a,ha⟩ := lift (hy i)
    rw [← ha,← map_rename]
    exact integral _
  · apply Subring.mul_mem
    · rw [Valuation.mem_integer_iff,Vars.map_incl,norm_C]
      exact hs
    · rw [← Vars.var_val r]
      exact (Vars.varInt r _ _).property

variable [DecidableEq Ω] (T R : Finset Ω) (ρ : T → Option σ) (n : ℕ)
    (b : Ω → K) (p : MvPolynomial Ω K)

theorem orbit_bound (hp : Bounded n p)
    (h : ∀ f : MvPolynomial (Rows T n) K,
      norm u (aeval (noisy (pureRows T (R ∪ T) n b p) s) f) =
      norm u (aeval (noisy (pureRows T R n b p) s) f)) (M : ℕ) :
    NoiseBound (Vars.observed r (pureRows T R n b p) s)
      ((Positions.box T n).family ρ K) M := by
  let G := Vars.observed r (pureRows T R n b p) s
  let φ := freeMap Ω (Rows T n) K
  let κ := Vars.integralConst r (Ω ⊕ Rows T n)
  let v := Vars.extVal r (Ω ⊕ Rows T n)
  have hι : G.ι = φ.comp C := (Vars.scalar _ _ _).trans freeMap_C.symm
  have hb : G.b = φ ∘ pureRows T R n b p := funext (Vars.center _ _ _)
  have hκ : v.integer.subtype.comp κ = G.ι.comp u.integer.subtype := by
    apply RingHom.ext
    intro a
    change (κ a).val = G.ι a.val
    rw [hι,show φ.comp C = _ from freeMap_C]
    exact Vars.const_val r _ a
  apply Probe.move_bound G _ (pureRows T (R ∪ T) n b p) κ hκ
    (extra T R ρ (oldVariable r Ω (Rows T n))) _ _ M
  · rw [Positions.family_map,hι,hb,extra_map,oldVariable_map]
    exact extra_orbit T R ρ n b p φ hp
  · intro f hf
    change norm u (aeval (noisy (pureRows T (R ∪ T) n b p) s) f) ≤ 1
    rw [h]
    exact (Vars.integral_test r _ s f).mp hf

end WeightedCube.Carrier

end

/-!
# Lifting a truncated reference tuple

A congruence of the ambient polynomials induces the same congruence
on every free coefficient table at an integral center. At every coarser
noise scale it leaves the values of arbitrary scalar tests unchanged.
This applies to the auxiliary probes without any degree restriction.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω K Γ : Type} [DecidableEq Ω] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation K Γ) (T R : Finset Ω) (n : ℕ) (b : Ω → K)
    (p pStar : MvPolynomial Ω K) {s t : K}

theorem pureRows_entry (i : Rows T n) :
    pureRows T R n b p i =
      coeff (exponent T n i) (joint (active T) (active R) b p) := by
  rw [pureRows_eq]
  rfl

theorem pureRows_integral (hb : ∀ i, b i ∈ u.integer) (hp : norm u p ≤ 1) (i : Rows T n) :
    norm u (pureRows T R n b p i) ≤ 1 := by
  rw [pureRows_entry]
  exact (norm_le_iff _).mpr (Spectrum.joint_in_ring T R b p u.integer hb ((norm_le_iff _).mp hp) _)

theorem pureRows_precision (hb : ∀ i, b i ∈ u.integer) (hs : s ≠ 0)
    (h : norm u (pStar - p) ≤ u s) (i : Rows T n) :
    norm u (pureRows T R n b pStar i - pureRows T R n b p i) ≤ u s := by
  obtain ⟨a,ha⟩ := within hs h
  rw [pureRows_entry,pureRows_entry,← coeff_sub,← map_sub,ha,map_mul,
    Spectrum.joint_C,coeff_C_mul,norm_C_mul]
  rw [mul_comm,← pureRows_entry]
  apply mul_le_of_le_one_of_le _ le_rfl
  exact pureRows_integral u T R n b _ hb (integral a) i

theorem pureRows_test (f : MvPolynomial (Rows T n) K) :
    norm u (aeval (noisy (samples T R n b p) t) (rename Sum.inl f)) =
      norm u (aeval (noisy (pureRows T R n b p) t) f) := by
  rw [project_norm_eq _ _ _ _ Sum.inl_injective,pureRows_eq]

theorem true_test (hb : ∀ i, b i ∈ u.integer) (hs : s ≠ 0)
    (h : norm u (pStar - p) ≤ u s) (ht : u s ≤ u t)
    (f : MvPolynomial (Rows T n) K) :
    norm u (aeval (noisy (pureRows T R n b pStar) t) f) =
      norm u (aeval (noisy (samples T R n b p) t) (rename Sum.inl f)) := by
  rw [pureRows_test]
  exact coarse_eq _ _ hs (pureRows_precision u T R n b p pStar hb hs h) ht f

end WeightedCube.Carrier

end
