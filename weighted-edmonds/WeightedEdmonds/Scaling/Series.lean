import WeightedEdmonds.Local.Shifts

/-
The same signed state over the coefficient section. Rows are written in
their canonical collected form. The minimum, precision loss and updated
dimension agree with the state over k. The profile is the evaluation at
T of the exact time-polynomial lift used by WSlope.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n d : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {ε : ℤ}

theorem minimum_map (φ : k →+* K) {μ : ℤ} (hm : IsMin (terms F) p μ) :
    IsMin (terms (MvPolynomial.map φ F)) p μ := by
  have he := support_map_of_injective F φ.injective
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := terms_mem.mp hx
    rw [he] at ha
    exact hm.1 _ (terms_mem.mpr ⟨a,ha,rfl⟩)
  · obtain ⟨x,hx,hv⟩ := hm.2
    obtain ⟨a,ha,rfl⟩ := terms_mem.mp hx
    refine ⟨_,terms_mem.mpr ⟨a,?_,rfl⟩,hv⟩
    rw [he]; exact ha

theorem minimum_unique {α : Type} {f : Support n α} {μ a : ℤ}
    (h : IsMin f p μ) (g : IsMin f p a) : μ = a := by
  obtain ⟨x,hx,he⟩ := h.2
  obtain ⟨y,hy,hf⟩ := g.2
  exact le_antisymm ((h.1 _ hy).trans_eq hf) ((g.1 _ hx).trans_eq he)

def Series.raised (l : Series r T) (p : Weight n) (s : State n k) (F : Poly n k) : State n K :=
  ⟨s.mu,s.prec,table (terms (MvPolynomial.map l.base F)) p s.mu s.prec⟩

theorem Series.raised_valid (l : Series r T) (hs : Valid (terms F) p s) :
    Valid (terms (MvPolynomial.map l.base F)) p (l.raised p s F) :=
  ⟨minimum_map _ hs.1,rfl⟩

theorem Series.raised_stage (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (hp : (d : ℤ) < s.prec) :
    Stage u T (MvPolynomial.map l.base F) p (l.raised p s F) d :=
  ⟨l.nz,l.small,l.mapped_coeffs _,l.raised_valid hs,
    fun i => (degree_map_le _ _ _).trans (hd i),hp⟩

theorem Series.same_loss (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (hp : (d : ℤ) < s.prec)
    (i : Fin n) (hε : -1 ≤ ε ∧ ε ≤ 1) :
    loss d i ε (l.raised p s F) = loss d i ε s := by
  have h := l.raised_stage hs hd hp
  have he := minimum_unique (step_min i h.valid (terms_bounded h.degree) hε h.margin)
    (minimum_map _ (step_min i hs (terms_bounded hd) hε hp))
  exact add_left_cancel he

theorem Series.profile_lift (l : Series r T) (hs : Valid (terms F) p s) :
    MvPolynomial.map l.eval (WSlope.Param.lifted F p s.mu) =
    profile T p s.mu (MvPolynomial.map l.base F) := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_map,WSlope.Param.lifted_coeff,map_mul,l.eval_C,map_pow,l.eval_X,
    profile_coeff l.nz,coeff_map]
  by_cases ha : a ∈ F.support
  · have ht := WSlope.Param.lift_nonnegative hs a ha
    have he : T ^ (dot p a - s.mu).toNat = T ^ (dot p a - s.mu) := by
      rw [← zpow_natCast,Int.toNat_of_nonneg ht]
    rw [he,mul_comm]
  · simp [notMem_support_iff.mp ha]

end WScaling.Change

end

/-
Identify the observed coefficient rows of the valuation proof with the
actual WSlope block lift. The difference from the stored polynomial
slice is always in the observation radius. At the endpoint q=P this is
still a reversible noise translation.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n d a P : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {σ : Fin n → Option (Fin a)}
    {e : Block a (Fin n)}

theorem mask_block (h : Labels e σ) (m : Fin n) :
    (mask σ m : MvPolynomial (Fin a) K) = extendBlock e X m := by
  by_cases hm : m ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hm
    rw [extendBlock_apply,mask,h.left]
  · have hn : σ m = none := by
      cases hs : σ m with
      | none => rfl
      | some i => exact False.elim (hm ⟨i,(h.right _ _ hs).symm⟩)
    rw [extendBlock_zero e X hm,mask,hn]

theorem chart_atBlock (h : Labels e σ) (x : Fin n → K) :
    chart (RingHom.id K) x σ = WSlope.Param.atBlock e x := by
  apply MvPolynomial.ringHom_ext <;> intro m
  · rw [chart_C,WSlope.Param.atBlock_C,RingHom.id_apply]
  · rw [chart_X,WSlope.Param.atBlock_X,mask_block h,add_comm]

theorem observe_atBlock (h : Labels e σ) (x : Fin n → K) (G : Poly n K) (d : ℕ) :
    WScaling.Change.observe (RingHom.id K) x σ G (WSlope.box (Fin a) d) =
    WSlope.Param.blockCoeffs d e G x := by
  funext j
  rw [WScaling.Change.observe,chart_atBlock h,WSlope.Param.atBlock_coeff]
  rfl

def blockSlice (F : Poly n k) (p : Weight n) (s : State n k) (P d : ℕ)
    (e : Block a (Fin n)) (θ : Fin n → k) :=
  centerPart e (WSlope.Global.observe a (coefficients d θ (WScaling.Interface.current F p s.mu P)))

theorem Series.full_block (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (h : Labels e σ) (θ : Fin n → k) (P : ℕ) :
    ∃ D : Local a d → WSlope.Tail k,
    (l.eval ∘ WSlope.fullSlice (blockSlice F p s P d e θ) D) =
    WScaling.Change.observe (RingHom.id K) (l.base ∘ θ) σ
      (profile T p s.mu (MvPolynomial.map l.base F)) (WSlope.box (Fin a) d) := by
  have hb : ∀ b i, degreeOf i (WSlope.Param.layers P (WSlope.Param.lifted F p s.mu) b) ≤ d := by
    rw [WSlope.Param.lifted_layers hs]
    exact WScaling.Interface.current_degree hd _ _ _
  obtain ⟨D,hD⟩ := WSlope.Param.block_lift P d (WSlope.Param.lifted F p s.mu) hb e θ
  rw [moved_coefficients _ _ _ hb,add_zero,WSlope.Param.lifted_layers hs] at hD
  have he : l.eval ∘ (Polynomial.C ∘ θ) = l.base ∘ θ := funext (fun i => l.eval_C _)
  exact ⟨D,by rw [blockSlice,hD,WSlope.Param.map_blockCoeffs,he,l.profile_lift hs,observe_atBlock h]⟩

end WScaling.Change

end

/-
Precision-P tails do not change any of the independent-noise values.
This supplies the endpoint comparison against WSlope's truncSeries.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n d a P : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {σ : Fin n → Option (Fin a)}
    {e : Block a (Fin n)}

theorem same_disc (u : Valuation K Γ) (y w : I → K) (t : K) (h : ∀ i, u (w i) ≤ 1) :
    Matches (Gauge.ofVal u) (RingHom.id K) (fun i => y i + t * w i)
      (Gauge.ofVal u) (RingHom.id K) y t := by
  have he : noise (RingHom.id K) (fun i => y i + t * w i) t =
      (shift w).comp (noise (RingHom.id K) y t) := by
    apply MvPolynomial.ringHom_ext <;> intro a
    · simp only [RingHom.comp_apply,noise_C,shift_C]
    · simp only [RingHom.comp_apply,noise_X,map_add,map_mul,shift_X,shift_C,RingHom.id_apply]
      ring
  intro f
  rw [disc,disc,he,RingHom.comp_apply]
  exact (Gauge.ofVal u).shift_eq h _

def Series.slice (l : Series r T) (B : WSlope.Slice P I k) : I → K :=
  l.eval ∘ truncSeries B

theorem Series.tail_match (l : Series r T) (B : WSlope.Slice P I k) (D : I → WSlope.Tail k) :
    Matches (Gauge.ofVal u) (RingHom.id K) (l.eval ∘ WSlope.fullSlice B D)
      (Gauge.ofVal u) (RingHom.id K) (l.slice B) (T ^ P) := by
  have he : l.eval ∘ WSlope.fullSlice B D =
      fun i => l.slice B i + T ^ P * l.eval (tailSeries D i) := by
    funext i
    rw [Function.comp_apply,full_series,Pi.add_apply,map_add,map_mul,map_pow,l.eval_X]
    rfl
  rw [he]
  exact same_disc u _ _ _ (fun _ => l.eval_integral _)

theorem Series.observe_match (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (h : Labels e σ) (θ : Fin n → k) (P : ℕ) :
    Matches (Gauge.ofVal u) (RingHom.id K)
      (WScaling.Change.observe (RingHom.id K) (l.base ∘ θ) σ
        (profile T p s.mu (MvPolynomial.map l.base F)) (WSlope.box (Fin a) d))
      (Gauge.ofVal u) (RingHom.id K) (l.slice (blockSlice F p s P d e θ)) (T ^ P) := by
  obtain ⟨D,hD⟩ := l.full_block hs hd h θ P
  rw [← hD]
  exact l.tail_match _ D

end WScaling.Change

end

/-
The polynomial at the center read by WSlope evaluates to the noise of
the truncated slice in the valued field. Factoring out the prescribed
order gives an integral lift with a prescribed reduction.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss

variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {P : ℕ}

def Series.curve (l : Series r T) :
    WSlope.Curve I k →+* MvPolynomial I K :=
  Polynomial.eval₂RingHom (MvPolynomial.map l.base) (C T)

theorem Series.curve_C (l : Series r T) (p : MvPolynomial I k) :
    l.curve (Polynomial.C p) = MvPolynomial.map l.base p := Polynomial.eval₂_C _ _

theorem Series.curve_X (l : Series r T) :
    l.curve (Polynomial.X : WSlope.Curve I k) = C T := Polynomial.eval₂_X _ _

theorem Series.curve_centerInput (l : Series r T) (B : WSlope.Slice P I k) (i : I) :
    l.curve (WSlope.centerInput B i) = C (l.slice B i) + C (T ^ P) * X i := by
  simp only [WSlope.centerInput,map_add,map_sum,map_mul,map_pow,l.curve_C,l.curve_X,map_C,map_X,
    Series.slice,Function.comp_apply,WSlope.Global.truncSeries,l.eval_C,l.eval_X]

theorem Series.curve_atCenter (l : Series r T) (B : WSlope.Slice P I k) (f : WSlope.Test I k) :
    l.curve (WSlope.atCenter B f) =
      noise (RingHom.id K) (l.slice B) (T ^ P) (MvPolynomial.map l.base f) := by
  have he : l.curve.comp (eval₂Hom (Polynomial.C.comp C) (WSlope.centerInput B)) =
      (noise (RingHom.id K) (l.slice B) (T ^ P)).comp (MvPolynomial.map l.base) := by
    apply MvPolynomial.ringHom_ext <;> intro a
    · simp only [RingHom.comp_apply,eval₂Hom_C,l.curve_C,map_C,noise_C,RingHom.id_apply]
    · simp only [RingHom.comp_apply,eval₂Hom_X',l.curve_centerInput,map_X,noise_X,RingHom.id_apply]
  exact DFunLike.congr_fun he f

def Series.scaled (l : Series r T) (f : WSlope.Test I k) (a : ℕ) : MvPolynomial I K :=
  C ((T ^ a)⁻¹) * MvPolynomial.map l.base f

theorem Series.curve_scaled (l : Series r T) (B : WSlope.Slice P I k)
    (f : WSlope.Test I k) (a : ℕ) (g : WSlope.Curve I k)
    (he : WSlope.atCenter B f = Polynomial.X ^ a * g) :
    noise (RingHom.id K) (l.slice B) (T ^ P) (l.scaled f a) = l.curve g := by
  rw [scaled,map_mul,noise_C,RingHom.id_apply,← l.curve_atCenter,he,map_mul,map_pow,
    l.curve_X,← map_pow,← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero a l.nz),map_one,one_mul]

end WScaling.Change

end

/-
Factoring out t^a from a lower-bounded WSlope probe gives an integral
polynomial in the independent noise. Its reduction is exactly the
coefficient knownReduced, including when the whole row vanishes.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss

variable {K k Γ I A : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {P : ℕ}

def Series.integralCurve (l : Series r T) :
    WSlope.Curve I k →+* MvPolynomial I u.integer :=
  Polynomial.eval₂RingHom (MvPolynomial.map l.constants) (C ⟨T,l.small.le⟩)

theorem Series.integralCurve_C (l : Series r T) (p : MvPolynomial I k) :
    l.integralCurve (Polynomial.C p) = MvPolynomial.map l.constants p := Polynomial.eval₂_C _ _

theorem Series.integralCurve_X (l : Series r T) :
    l.integralCurve (Polynomial.X : WSlope.Curve I k) = C ⟨T,l.small.le⟩ :=
  Polynomial.eval₂_X _ _

theorem Series.curve_lift (l : Series r T) (p : WSlope.Curve I k) :
    MvPolynomial.map u.integer.subtype (l.integralCurve p) = l.curve p := by
  have he : (MvPolynomial.map (σ := I) u.integer.subtype).comp l.integralCurve = l.curve := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,l.integralCurve_C,map_map,l.curve_C,Series.base]
    · rw [RingHom.comp_apply,l.integralCurve_X,map_C,l.curve_X]
      rfl
  exact DFunLike.congr_fun he p

theorem Series.curve_reduction (l : Series r T) (p : WSlope.Curve I k) :
    MvPolynomial.map r.red (l.integralCurve p) = p.coeff 0 := by
  have hc : r.red.comp l.constants = RingHom.id k := RingHom.ext l.lift
  have he : (MvPolynomial.map (σ := I) r.red).comp l.integralCurve = Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,l.integralCurve_C,map_map,hc,map_id]
      simp
    · rw [RingHom.comp_apply,l.integralCurve_X,map_C,l.red_T,map_zero]
      simp
  exact DFunLike.congr_fun he p

theorem Series.curve_integral (l : Series r T) (p : WSlope.Curve I k) :
    (Gauge.ofVal u).gauss (l.curve p) ≤ 1 := by
  rw [← l.curve_lift]
  exact integral _

theorem Series.reduced_curve (l : Series r T) (p : WSlope.Curve I k) :
    reduced r.red (l.curve p) (l.curve_integral p) = p.coeff 0 := by
  have he : (integral_lift (l.curve p) (l.curve_integral p)).choose = l.integralCurve p :=
    MvPolynomial.map_injective _ u.integer.subtype_injective
      ((integral_lift (l.curve p) (l.curve_integral p)).choose_spec.trans (l.curve_lift p).symm)
  rw [reduced,he,l.curve_reduction]

theorem reduced_nonzero (r : Data u k) (p : MvPolynomial I K)
    (hp : (Gauge.ofVal u).gauss p ≤ 1) :
    reduced r.red p hp ≠ 0 ↔ (Gauge.ofVal u).gauss p = 1 := by
  rw [reduced,red_nonzero,(integral_lift p hp).choose_spec]
  rfl

theorem Series.center_integral (l : Series r T) (B : WSlope.Slice P I k)
    (f : WSlope.Test I k) (e : ℕ) (hl : ∀ j < e, (WSlope.atCenter B f).coeff j = 0) :
    disc (Gauge.ofVal u) (RingHom.id K) (l.slice B) (T ^ P) (l.scaled f e) ≤ 1 := by
  obtain ⟨g,hg⟩ := Polynomial.X_pow_dvd_iff.mpr hl
  rw [disc,l.curve_scaled B f e g hg]
  exact l.curve_integral _

theorem Series.center_reduced (l : Series r T) (B : WSlope.Slice P I k)
    (f : WSlope.Test I k) (e : ℕ) (hl : ∀ j < e, (WSlope.atCenter B f).coeff j = 0) :
    reduced r.red (noise (RingHom.id K) (l.slice B) (T ^ P) (l.scaled f e))
      (l.center_integral B f e hl) = (WSlope.atCenter B f).coeff e := by
  obtain ⟨g,hg⟩ := Polynomial.X_pow_dvd_iff.mpr hl
  have he := l.curve_scaled B f e g hg
  have hc : (WSlope.atCenter B f).coeff e = g.coeff 0 := by
    rw [hg,Polynomial.coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self]
  have hi := l.center_integral B f e hl
  unfold disc at hi
  change reduced r.red _ hi = _
  rw [hc]
  revert hi
  rw [he]
  exact fun _ => l.reduced_curve g

end WScaling.Change

end

/-
Equivalence with the exact WSlope.Good condition. The formal gradient
minor is precisely one of the response matrices enumerated by WSlope.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss

variable {K k Γ I A : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {P : ℕ}

def Series.probes (l : Series r T) (f : A → WSlope.Test I k) (ord : A → ℕ) :
    A → MvPolynomial I K := fun a => l.scaled (f a) (ord a)

theorem Series.probes_integral (l : Series r T) (B : WSlope.Slice P I k)
    (f : A → WSlope.Test I k) (ord : A → ℕ) (hl : WSlope.Global.LowerAt B f ord) :
    ∀ a, disc (Gauge.ofVal u) (RingHom.id K) (l.slice B) (T ^ P) (l.probes f ord a) ≤ 1 :=
  fun a => l.center_integral B _ _ (hl a)

theorem Series.probes_reduced (l : Series r T) (B : WSlope.Slice P I k)
    (f : A → WSlope.Test I k) (ord : A → ℕ) (hl : WSlope.Global.LowerAt B f ord) (a : A) :
    reduced r.red (noise (RingHom.id K) (l.slice B) (T ^ P) (l.probes f ord a))
      (l.probes_integral B f ord hl a) = WSlope.knownReduced B f ord a :=
  l.center_reduced _ _ _ (hl a)

theorem Series.probes_nonzero (l : Series r T) (B : WSlope.Slice P I k)
    (f : A → WSlope.Test I k) (ord : A → ℕ) (hl : WSlope.Global.LowerAt B f ord) (a : A) :
    1 ≤ disc (Gauge.ofVal u) (RingHom.id K) (l.slice B) (T ^ P) (l.probes f ord a) ↔
      WSlope.knownReduced B f ord a ≠ 0 := by
  rw [← l.probes_reduced B f ord hl a,reduced_nonzero]
  exact ⟨fun h => le_antisymm (l.probes_integral B f ord hl a) h,fun h => h.ge⟩

abbrev missing (known : I → Prop) : WSlope.Missing known → I := Subtype.val

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem Series.response_matrix (l : Series r T) (B : WSlope.Slice P I k)
    (f : A → WSlope.Test I k) (ord : A → ℕ) (hl : WSlope.Global.LowerAt B f ord)
    (known : I → Prop) [DecidablePred known] (a : Choice A (WSlope.Missing known) I) :
    (reducedGradient r.red (l.probes f ord) (missing known)
      (l.probes_integral B f ord hl)).submatrix a id =
    WSlope.systemMatrix known (fun j => (a j).1) (fun j => (a j).2)
      (WSlope.knownReduced B f ord) := by
  ext i j
  simp only [Matrix.submatrix_apply,reducedGradient,Matrix.of_apply,
    WSlope.systemMatrix,WSlope.entry,WSlope.tangent_unit,id_eq,missing,
    l.probes_reduced B f ord hl]

theorem Series.probes_rank (l : Series r T) (B : WSlope.Slice P I k)
    (f : A → WSlope.Test I k) (ord : A → ℕ) (hl : WSlope.Global.LowerAt B f ord)
    (known : I → Prop) [DecidablePred known] :
    MinorAt (Gauge.ofVal u) (gradient (RingHom.id K) (l.slice B) (T ^ P)
      (l.probes f ord) (missing known)) 1 ↔
    WSlope.Good known (WSlope.knownReduced B f ord) := by
  rw [witness_iff_independent r.red r.unit _ _ (l.probes_integral B f ord hl),
    independent_iff_picked]
  constructor
  · rintro ⟨a,ha⟩
    rw [l.response_matrix B f ord hl known] at ha
    exact WSlope.matrix_good known _ _ _ (isUnit_iff_ne_zero.mpr ha)
  · intro h
    obtain ⟨row,expo,hu⟩ := WSlope.exists_minor known _ h
    refine ⟨fun i => (row i,expo i),?_⟩
    rw [l.response_matrix B f ord hl known]
    exact hu.ne_zero

end WScaling.Change

end

/-
A determinant threshold and one value per row group suffice for the
actual slope oracle. No integrality is included in this condition.
Its equivalence to the oracle certificate uses the universal polynomial
lower bounds, already supplied by WSlope.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K R S k Γ I A : Type} [Field K] [CommRing R] [CommRing S] [Field k]
    [LinearOrderedCommGroupWithZero Γ] [Fintype I] [DecidableEq I]
    {u : Valuation K Γ} {r : Data u k} {T : K} {P : ℕ}
    {v : Gauge R Γ} {φ : K →+* R} {y : I → R}
    {w : Gauge S Γ} {ψ : K →+* S} {z : I → S}

def Receipt (v : Gauge R Γ) (φ : K →+* R) (y : I → R) (t : K)
    (F : A → MvPolynomial I K) (known : I → Prop) [DecidablePred known]
    (peers : A → List A) : Prop :=
  (∀ a, ∃ b ∈ peers a, 1 ≤ disc v φ y t (F b)) ∧
    MinorAt v (gradient φ y t F (missing known)) 1

theorem Matches.receipt (h : Matches v φ y w ψ z T) (F : A → MvPolynomial I K)
    (known : I → Prop) [DecidablePred known] (peers : A → List A) :
    Receipt v φ y T F known peers ↔ Receipt w ψ z T F known peers := by
  simp only [Receipt,h.gradient_witness,h _]

theorem Series.receipt_iff (l : Series r T) (B : WSlope.Slice P I k)
    (f : A → WSlope.Test I k) (ord : A → ℕ) (hl : LowerAt B f ord)
    (known : I → Prop) [DecidablePred known] (peers : A → List A) :
    Receipt (Gauge.ofVal u) (RingHom.id K) (l.slice B) (T ^ P)
      (l.probes f ord) known peers ↔
    (∀ a, ∃ b ∈ peers a, WSlope.knownReduced B f ord b ≠ 0) ∧
      WSlope.Good known (WSlope.knownReduced B f ord) := by
  simp only [Receipt,l.probes_rank B f ord hl known,l.probes_nonzero B f ord hl]

variable {n d a : ℕ} {p : Weight n} {F : Poly n k} {s : State n k}

def Series.input (l : Series r T) (F : Poly n k) (p : Weight n)
    (s : State n k) (θ : Fin n → k) (σ : Fin n → Option (Fin a)) (d : ℕ) :=
  WScaling.Change.observe (RingHom.id K) (l.base ∘ θ) σ
    (profile T p s.mu (MvPolynomial.map l.base F)) (WSlope.box (Fin a) d)

def stateAt (F : Poly n k) (p : Weight n) (s : State n k) (P d : ℕ) (θ : Fin n → k) :=
  coefficients d θ (WScaling.Interface.current F p s.mu P)

theorem lower_origin {B : Full P d (Fin n) k} {e : Block a (Fin n)}
    {f : A → WSlope.Test (Local a d) k} {ord : A → ℕ}
    (h : UniversalLower B e f ord) :
    LowerAt (centerPart e (WSlope.Global.observe a B)) f ord := by
  have hm : mapFull (RingHom.id k) B = B := rfl
  have ht : WSlope.mapTests (RingHom.id k) f = f := by
    funext b
    exact MvPolynomial.map_id _
  have hv := lower_at_shift (RingHom.id k) 0 B e f ord h
  rw [hm,ht,moved_zero] at hv
  exact hv

theorem Series.certificate_iff (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (θ : Fin n → k) (P : ℕ)
    (e : Block a (Fin n)) (σ : Fin n → Option (Fin a)) (h : Labels e σ)
    (sys : System a d A k) (ord : A → ℕ)
    (hl : UniversalLower (stateAt F p s P d θ) e sys.tests ord)
    (hc : ∀ i j, j ∈ sys.peers i → ord j = ord i) :
    Receipt (Gauge.ofVal u) (RingHom.id K) (l.input F p s θ σ d) (T ^ P)
      (l.probes sys.tests ord) (Known a d) sys.peers ↔
      CertifiedAt sys (stateAt F p s P d θ) e ord := by
  rw [Series.input,(l.observe_match hs hd h θ P).receipt]
  have hb : LowerAt (blockSlice F p s P d e θ) sys.tests ord := lower_origin hl
  rw [l.receipt_iff _ _ _ hb]
  exact ⟨fun hh => ⟨hl,hc,hh.1,hh.2⟩,fun h => ⟨h.attained,h.good⟩⟩

end WScaling.Change

end

/-
A maximizing coefficient and a maximizing differential minor survive
generically on any polynomial chart over the coefficient field. This
version uses inequalities at threshold one, so no universal integrality
of the specialized chart has to be assumed.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial Weighted.Gauss WSlope.Global

variable {K k Γ I A U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T t : K} {P : ℕ}

def Series.specialize (l : Series r T) (c : U → k) : MvPolynomial U K →+* K :=
  MvPolynomial.eval (l.base ∘ c)

theorem Series.specialize_C (l : Series r T) (c : U → k) :
    (l.specialize c).comp C = RingHom.id K := atPoint_C u (l.constants ∘ c)

theorem Series.specialize_bound (l : Series r T) (c : U → k) (p : MvPolynomial U K) :
    u (l.specialize c p) ≤ Weighted.Gauss.norm u p :=
  WScaling.Change.eval_integral u (l.constants ∘ c) p

variable {Y : I → MvPolynomial U K}

theorem Series.disc_bound (l : Series r T) (c : U → k) (Y : I → MvPolynomial U K)
    (t : K) (f : MvPolynomial I K) :
    disc (Gauge.ofVal u) (RingHom.id K) (l.specialize c ∘ Y) t f ≤
      disc ((Gauge.ofVal u).poly U) C Y t f :=
  atPoint_integral u (l.constants ∘ c) Y t f

variable [Fintype I] [DecidableEq I] {F : A → MvPolynomial I K} {known : I → Prop}
    [DecidablePred known] {peers : A → List A}

theorem Series.minor_specialize (l : Series r T) (c : U → k) (Y : I → MvPolynomial U K)
    (t : K) (F : A → MvPolynomial I K) (known : I → Prop) [DecidablePred known]
    (a : Choice A (WSlope.Missing known) I) :
    minor (gradient (RingHom.id K) (l.specialize c ∘ Y) t F (missing known)) a =
    l.specialize c (minor (gradient C Y t F (missing known)) a) := by
  rw [← minor_map]
  have he : onCoeffs (l.specialize c) (gradient C Y t F (missing known)) =
      gradient (RingHom.id K) (l.specialize c ∘ Y) t F (missing known) :=
    atPoint_gradient u (l.constants ∘ c) _ _ _ _
  rw [he]

theorem Series.receipt_lift (l : Series r T) (c : U → k)
    (h : Receipt (Gauge.ofVal u) (RingHom.id K) (l.specialize c ∘ Y) t F known peers) :
    Receipt ((Gauge.ofVal u).poly U) C Y t F known peers := by
  obtain ⟨hf,a,ha⟩ := h
  constructor
  · intro i
    obtain ⟨j,hj,hv⟩ := hf i
    exact ⟨j,hj,hv.trans (l.disc_bound _ _ _ _)⟩
  · rw [l.minor_specialize] at ha
    exact ⟨a,ha.trans (l.specialize_bound _ _)⟩

end WScaling.Change

end

/-
Polynomial charts over the coefficient field. The tuple of observations
at the lifted chart carries exactly the local index set used by WSlope,
and commutes with specialization of the free chart parameters.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss

variable {K k Γ U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a : ℕ}

def point (δ : Fin n → MvPolynomial U k) (c : U → k) : Fin n → k :=
  MvPolynomial.eval c ∘ δ

def Series.liftChart (l : Series r T) (δ : Fin n → MvPolynomial U k) :
    Fin n → MvPolynomial U K := MvPolynomial.map l.base ∘ δ

theorem Series.liftChart_integral (l : Series r T) (δ : Fin n → MvPolynomial U k)
    (i : Fin n) : ((Gauge.ofVal u).poly U) (l.liftChart δ i) ≤ 1 := by
  apply (Gauge.ofVal u).gauss_le.mpr
  intro a
  rw [Series.liftChart,Function.comp_apply,coeff_map]
  exact l.base_integral _

theorem Series.specialize_liftChart (l : Series r T) (c : U → k)
    (δ : Fin n → MvPolynomial U k) :
    l.specialize c ∘ l.liftChart δ = l.base ∘ point δ c := by
  funext i
  exact eval_lift l.base c (δ i)

def Series.dataset (l : Series r T) (F : Poly n k) (p : Weight n) (s : State n k)
    (x : Fin n → MvPolynomial U K) (σ : Fin n → Option (Fin a)) (d : ℕ) :=
  observe C x σ (profile T p s.mu (MvPolynomial.map l.base F)) (WSlope.box (Fin a) d)

theorem Series.specialize_dataset (l : Series r T) (c : U → k) (F : Poly n k)
    (p : Weight n) (s : State n k) (δ : Fin n → MvPolynomial U k)
    (σ : Fin n → Option (Fin a)) (d : ℕ) :
    l.specialize c ∘ l.dataset F p s (l.liftChart δ) σ d =
    l.input F p s (point δ c) σ d := by
  rw [Series.dataset,observe_natural _ (l.specialize_C _),l.specialize_liftChart]
  rfl

theorem Series.specialize_generic (l : Series r T) (θ : Fin n → k) (F : Poly n k)
    (p : Weight n) (s : State n k) (σ : Fin n → Option (Fin a)) (d : ℕ) :
    l.specialize θ ∘ l.dataset F p s X σ d = l.input F p s θ σ d := by
  have hx : l.specialize θ ∘ X = l.base ∘ θ :=
    funext (fun i => MvPolynomial.eval_X i)
  rw [Series.dataset,observe_natural _ (l.specialize_C _),hx]
  rfl

end WScaling.Change

end

/-
From a reference WSlope certificate to the same orders on an assigned
polynomial chart. There is no assumption on minors of the assigned chart.
The lower bound propagates by translation. Attainment and rank propagate
by matching the noisy tests, including the polynomials encoding minors.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ U A : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d P : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {θ : Fin n → k}
    {δ : Fin n → MvPolynomial U k} {e : Block a (Fin n)} {σ : Fin n → Option (Fin a)}
    {sys : System a d A k} {ord : A → ℕ}

theorem lower_transfer (hd : ∀ i, degreeOf i F ≤ d)
    (h : UniversalLower (stateAt F p s P d θ) e sys.tests ord) (z : Fin n → k) :
    UniversalLower (stateAt F p s P d z) e sys.tests ord := by
  have ht := h.moved (z - θ)
  rw [stateAt,moved_coefficients _ _ _ (WScaling.Interface.current_degree hd _ _ _),
    sub_add_cancel] at ht
  exact ht

theorem Series.receipt_generic (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (he : Labels e σ)
    (h : CertifiedAt sys (stateAt F p s P d θ) e ord) :
    Receipt ((Gauge.ofVal u).poly (Fin n)) C (l.dataset F p s X σ d) (T ^ P)
      (l.probes sys.tests ord) (Known a d) sys.peers := by
  apply l.receipt_lift θ
  rw [l.specialize_generic]
  exact (l.certificate_iff hs hd θ P e σ he sys ord h.lower h.common).mpr h

end WScaling.Change

end

/-
Move from the old selected observation array on I to a new WSlope block
indexed by Fin a, keeping any subfamily of labels after changing i ∈ I.
The number of output layers is the actual remaining precision. The new
orders need only be witnessed at a reference point in the full space.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ U A I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {θ : Fin n → k} {ε : ℤ}
    {δ : Fin n → MvPolynomial U k} {e : Block a (Fin n)}
    {sys : System a d A k} {ord : A → ℕ}

theorem Series.after_raised (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (hp : (d : ℤ) < s.prec)
    (m : Fin n) (hε : -1 ≤ ε ∧ ε ≤ 1) :
    after d m ε T p (l.raised p s F) (MvPolynomial.map l.base F) =
    profile T (change p m ε) (step d m ε s).mu (MvPolynomial.map l.base F) := by
  simp only [after,step,l.same_loss hs hd hp m hε]
  rfl

theorem Series.radius_raised (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (hp : (d : ℤ) < s.prec)
    (m : Fin n) (hε : -1 ≤ ε ∧ ε ≤ 1) :
    T ^ (step d m ε (l.raised p s F)).prec = T ^ (step d m ε s).prec.toNat := by
  have hpos := (sub_pos.mpr hp).trans_le (step_precision m hs (terms_bounded hd) hε hp).1
  rw [← zpow_natCast,Int.toNat_of_nonneg hpos.le]
  simp only [step,l.same_loss hs hd hp m hε]
  rfl

variable [Fintype I] {b : I → Fin n} {σ : Fin n → Option I}

def Series.Prepared (l : Series r T) (F : Poly n k) (p : Weight n) (s : State n k)
    (d : ℕ) (b : I → Fin n) (σ : Fin n → Option I) (δ : Fin n → MvPolynomial U k) : Prop :=
  Selected u T (MvPolynomial.map l.base F) p (l.raised p s F) d b σ
    ((Gauge.ofVal u).poly U) C (l.liftChart δ)

variable [DecidableEq I] {l : Series r T}

theorem Series.Prepared.next_matches (h : l.Prepared F p s d b σ δ)
    (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d)
    (ρ : I → Option (Fin a)) (i : I) (hε : -1 ≤ ε ∧ ε ≤ 1) :
    Matches ((Gauge.ofVal u).poly (Fin n)) C
      (l.dataset F (change p (b i) ε) (step d (b i) ε s) X (restrict σ ρ) d)
      ((Gauge.ofVal u).poly U) C
      (l.dataset F (change p (b i) ε) (step d (b i) ε s) (l.liftChart δ) (restrict σ ρ) d)
      (T ^ (step d (b i) ε s).prec.toNat) := by
  unfold Series.Prepared at h
  have hm := h.move ρ i hε (WSlope.box (Fin a) d)
  rw [l.after_raised hs hd h.stage.margin _ hε,l.radius_raised hs hd h.stage.margin _ hε] at hm
  exact hm

end WScaling.Change

end

/-
Adjoining a changed label to a WSlope block costs at most one additional
coordinate. Both cases are treated explicitly, including a target block
of arity zero. No reindexing hypothesis on the determinant is used.
-/

noncomputable section
namespace WScaling.Change
open WSlope.Global

variable {n a b : ℕ}

open scoped Classical in
def blockLabels (e : Block a (Fin n)) (m : Fin n) : Option (Fin a) :=
  if h : m ∈ Set.range e then some h.choose else none

theorem blockLabels_spec (e : Block a (Fin n)) : Labels e (blockLabels e) := by
  constructor
  · intro i
    have h : e i ∈ Set.range e := ⟨i,rfl⟩
    rw [blockLabels,dif_pos h,e.injective h.choose_spec]
  · intro m j hj
    unfold blockLabels at hj
    split at hj
    next h =>
      rw [← Option.some.inj hj]
      exact h.choose_spec.symm
    next => contradiction

def prepend (e : Block a (Fin n)) (m : Fin n) (h : m ∉ Set.range e) :
    Block (a+1) (Fin n) where
  toFun := Fin.cons (α := fun _ => Fin n) m e
  inj' := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_succ,Fin.cons_zero] at hij
    · rfl
    · exact False.elim (h ⟨_,hij.symm⟩)
    · exact False.elim (h ⟨_,hij⟩)
    · exact congrArg Fin.succ (e.injective hij)

def strip (a : ℕ) : Fin (a+1) → Option (Fin a) :=
  Fin.cons (α := fun _ => Option (Fin a)) none some

theorem prepend_labels (e : Block a (Fin n)) (m : Fin n) (h : m ∉ Set.range e) :
    Labels e (restrict (blockLabels (prepend e m h)) (strip a)) := by
  have he (j : Fin a) : prepend e m h j.succ = e j := Fin.cons_succ (α := fun _ => Fin n) m e j
  have hb := blockLabels_spec (prepend e m h)
  constructor
  · intro j
    rw [restrict,← he,hb.left]
    exact Fin.cons_succ (α := fun _ => Option (Fin a)) none some j
  · intro x j hx
    unfold restrict at hx
    cases hh : blockLabels (prepend e m h) x with
    | none => rw [hh] at hx; contradiction
    | some i =>
      rw [hh] at hx
      have hi := hb.right _ _ hh
      cases i using Fin.cases with
      | zero => contradiction
      | succ t =>
        have hu : some t = some j := by
          simpa [strip] using hx
        rw [hi,he,Option.some.inj hu]

theorem cover_block (e : Block a (Fin n)) (m : Fin n) :
    ∃ b : ℕ, b ≤ a+1 ∧ ∃ (f : Block b (Fin n)) (i : Fin b) (ρ : Fin b → Option (Fin a)),
      f i = m ∧ Labels e (restrict (blockLabels f) ρ) := by
  by_cases h : m ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    refine ⟨a,Nat.le_succ _,e,i,some,rfl,?_⟩
    have hr : restrict (blockLabels e) some = blockLabels e := by
      funext x
      simp [restrict]
    rw [hr]
    exact blockLabels_spec e
  · exact ⟨a+1,le_rfl,prepend e m h,0,strip a,rfl,prepend_labels e m h⟩

def singletonBlock (m : Fin n) : Block 1 (Fin n) :=
  ⟨fun _ => m,fun _ _ _ => Subsingleton.elim _ _⟩

end WScaling.Change

end
