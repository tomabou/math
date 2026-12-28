import WeightedEdmonds.Scaling.Parametric

/-!
# Degree-preserving specialization of Gauss values

After constant normalization a nonzero residue polynomial guards the
desired Gauss value. Its degree never exceeds the degree of the original
polynomial, including over finite residue fields.
-/

noncomputable section
namespace WScaling.Change.Series

open MvPolynomial Weighted.Gauss WSlope.Param

variable {K k Γ I A U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T t : K} {D : ℕ}

theorem reduced_degree (r : Data u k) (p : MvPolynomial U u.integer) :
    (MvPolynomial.map r.red p).totalDegree ≤ (MvPolynomial.map u.integer.subtype p).totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (show Function.Injective u.integer.subtype from
    fun _ _ h => Subtype.ext h)]
  apply Finset.sup_mono
  exact support_map_subset _ _

theorem specialize_budget (l : Series r T) (p : MvPolynomial U K) :
    Budget (fun c => u (l.specialize c p) = Weighted.Gauss.norm u p) p.totalDegree := by
  by_cases hp : p = 0
  · subst p
    exact ⟨1,one_ne_zero,by simp,fun _ _ => by simp⟩
  obtain ⟨a,ha,hm⟩ := Weighted.Gauss.normalized u hp
  obtain ⟨g,hg⟩ := Weighted.Gauss.lift hm.le
  have hd := reduced_degree r g
  rw [hg] at hd
  refine ⟨MvPolynomial.map r.red g,(red_nonzero r g).mpr (hg.symm ▸ hm),?_,?_⟩
  · apply hd.trans
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
  · intro c hc
    have hh : r.red ∘ (l.constants ∘ c) = c := funext (fun _ => l.lift _)
    have hv : u (l.specialize c (C a * p)) = 1 := by
      rw [← hg]
      change u (MvPolynomial.eval (u.integer.subtype ∘ (l.constants ∘ c)) _) = _
      rw [← hh,eval_lift] at hc
      rw [eval_lift]
      exact (r.unit _).mp hc
    rw [norm_C_mul] at hm
    rw [map_mul,specialize,MvPolynomial.eval_C,u.map_mul] at hv
    exact mul_left_cancel₀ (u.pos_iff.mpr ha).ne' (hv.trans hm.symm)

variable {Y : I → MvPolynomial U K}

theorem disc_budget (l : Series r T) (t : K) {f : MvPolynomial I K}
    (h : WSlope.Param.Bounded (noise C Y t f) D) :
    Budget (fun c =>
      disc (Gauge.ofVal u) (RingHom.id K) (l.specialize c ∘ Y) t f =
        disc ((Gauge.ofVal u).poly U) C Y t f) D := by
  obtain ⟨a,ha⟩ := ((Gauge.ofVal u).poly U).attained (noise C Y t f)
  apply ((l.specialize_budget (coeff a (noise C Y t f))).weaken (h a)).mono
  intro c hc
  apply le_antisymm (l.disc_bound _ _ _ _)
  apply le_trans _ ((Gauge.ofVal u).coeff_le _ a)
  rw [← noise_natural _ (l.specialize_C c),coeff_map,Gauge.ofVal_apply,disc,ha,hc]
  exact le_rfl

variable [Fintype I] [DecidableEq I] [Fintype A]
    {F : A → MvPolynomial I K} {known : I → Prop} [DecidablePred known] {peers : A → List A}

theorem receipt_budget (l : Series r T)
    (h : Receipt ((Gauge.ofVal u).poly U) C Y t F known peers)
    (hd : ∀ i, WSlope.Param.Bounded (noise C Y t (F i)) D) :
    Budget (fun c =>
      Receipt (Gauge.ofVal u) (RingHom.id K) (l.specialize c ∘ Y) t F known peers)
      (Fintype.card (WSlope.Missing known) * D + Fintype.card A * D) := by
  obtain ⟨hf,a,ha⟩ := h
  have ho := budget_all (fun i => l.disc_budget t (hd i))
  have hm := l.specialize_budget (minor (gradient C Y t F (missing known)) a)
  have hb : (minor (gradient C Y t F (missing known)) a).totalDegree ≤
      Fintype.card (WSlope.Missing known) * D := by
    apply det_degree
    exact fun i j => (hd (a i).1).diff _ _
  apply ((hm.weaken hb).and ho).mono
  intro c hc
  constructor
  · intro i
    obtain ⟨j,hj,hv⟩ := hf i
    exact ⟨j,hj,hv.trans_eq (hc.2 j).symm⟩
  · refine ⟨a,?_⟩
    rw [l.minor_specialize,Gauge.ofVal_apply,hc.1]
    exact ha

end WScaling.Change.Series

end

/-!
# Degree costs for noisy polynomial observations

The total degree in the free chart coordinates is bounded by n*d for
the observed coefficients and by B*n*d after substituting a probe of
degree B. Neither valuation normalization nor time rescaling increases
these degrees.
-/

noncomputable section
namespace WScaling.Change.Series

open MvPolynomial Weighted.Gauss WSlope.Param WSlope.Global WScaling.Polynomial

variable {K k Γ I A U V : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T t : K} {D B n a d : ℕ}

theorem bounded_eval [Fintype I] (y : I → Nested U V K)
    (hy : ∀ i, WSlope.Param.Bounded (y i) D) (f : MvPolynomial I K)
    (hf : f.totalDegree ≤ B) :
    WSlope.Param.Bounded (eval₂Hom (C.comp C) y f) (B*D) := by
  rw [f.as_sum,map_sum]
  apply bound_sum
  intro m hm
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),RingHom.comp_apply]
  have hc := boundC (σ := V) (le_of_eq (totalDegree_C (σ := U) (coeff m f)))
  have hp := bound_prod Finset.univ (fun i => y i ^ m i)
    (fun i => m i * D) (fun i => (hy i).pow _)
  apply (hc.mul hp).mono
  rw [zero_add,← Finset.sum_mul]
  have ht := (le_totalDegree hm).trans hf
  rw [Finsupp.sum_fintype _ _ (by simp)] at ht
  exact Nat.mul_le_mul_right _ ht

theorem bounded_noise [Fintype I] (Y : I → MvPolynomial U K)
    (h : ∀ i, (Y i).totalDegree ≤ D) (t : K) (f : MvPolynomial I K)
    (hf : f.totalDegree ≤ B) : WSlope.Param.Bounded (noise C Y t f) (B*D) := by
  apply bounded_eval _ _ _ hf
  intro i
  apply (boundC (h i)).add
  exact ((boundC (le_of_eq (totalDegree_C t))).mul (boundX i)).mono (Nat.zero_le _)

theorem bounded_chart [Fintype I] (Y : I → MvPolynomial U K)
    (h : ∀ i, (Y i).totalDegree ≤ 1) (σ : I → Option V) (f : MvPolynomial I K)
    (hf : f.totalDegree ≤ B) : WSlope.Param.Bounded (chart C Y σ f) B := by
  rw [← Nat.mul_one B]
  apply bounded_eval _ _ _ hf
  intro i
  apply (boundC (h i)).add
  unfold mask
  split
  · intro j; simp
  · exact (boundX _).mono (Nat.zero_le _)

theorem degree_map (φ : k →+* K) (f : MvPolynomial I k) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  exact support_map_subset _ _

theorem probe_degree [Fintype I] [Fintype A] (l : Series r T)
    (f : A → WSlope.Test I k) (ord : A → ℕ) (i : A) :
    (l.probes f ord i).totalDegree ≤ testDegree f := by
  unfold probes scaled
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (degree_map _ _).trans
  apply Finset.sup_le
  intro m hm
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact testDegree_bound f i m hm

variable {F : Poly n k} {p : Weight n} {s : State n k}
    {δ : Fin n → MvPolynomial U k}

theorem lifted_affine (l : Series r T)
    (hδ : ∀ i, (δ i).totalDegree ≤ 1) (i : Fin n) :
    (l.liftChart δ i).totalDegree ≤ 1 :=
  (degree_map l.base _).trans (hδ i)

theorem profile_total (l : Series r T) (hd : ∀ i, degreeOf i F ≤ d)
    (p : Weight n) (μ : ℤ) :
    (profile T p μ (MvPolynomial.map l.base F)).totalDegree ≤ n*d := by
  apply total_bound
  intro i
  apply (profile_degree l.nz _ _ _ i).trans
  exact degreeOf_le_iff.mpr fun m hm =>
    degreeOf_le_iff.mp (hd i) m (support_map_subset _ _ hm)

theorem dataset_degree (l : Series r T) (hd : ∀ i, degreeOf i F ≤ d)
    (hδ : ∀ i, (δ i).totalDegree ≤ 1) (p : Weight n) (s : State n k)
    (σ : Fin n → Option (Fin a)) (i : Local a d) :
    (l.dataset F p s (l.liftChart δ) σ d i).totalDegree ≤ n*d :=
  bounded_chart _ (l.lifted_affine hδ) σ _ (l.profile_total hd p s.mu) _

end WScaling.Change.Series

end

/-!
# The same chart transfer over a finite field

An affine chart restriction has an explicit witness polynomial whose
degree is exactly bounded by the previously used block budget. No
intermediate passage to a numerical point outside a finite grid is
needed.
-/

noncomputable section
namespace WScaling.Change.Series

open MvPolynomial Weighted.Gauss WSlope.Param WSlope.Global WScaling.Polynomial

variable {K k Γ U A : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d P : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {θ : Fin n → k}
    {δ : Fin n → MvPolynomial U k} {e : Block a (Fin n)} {σ : Fin n → Option (Fin a)}
    {sys : System a d A k} {ord : A → ℕ}

theorem certificate_budget [Fintype A] (l : Series r T) (hs : Valid (terms F) p s)
    (hd : ∀ i, degreeOf i F ≤ d) (hδ : ∀ i, (δ i).totalDegree ≤ 1)
    (he : Labels e σ)
    (h : CertifiedAt sys (stateAt F p s P d θ) e ord)
    (hm : Matches ((Gauge.ofVal u).poly (Fin n)) C (l.dataset F p s X σ d)
      ((Gauge.ofVal u).poly U) C (l.dataset F p s (l.liftChart δ) σ d) (T ^ P)) :
    Budget (fun c => CertifiedAt sys (stateAt F p s P d (point δ c)) e ord)
      (blockCost n sys.tests) := by
  have hh := (hm.receipt _ _ _).mp (l.receipt_generic hs hd he h)
  have hb := l.receipt_budget hh (fun i => bounded_noise _
    (l.dataset_degree hd hδ p s σ) _ _ (l.probe_degree sys.tests ord i))
  apply hb.mono
  intro c hc
  rw [l.specialize_dataset] at hc
  exact (l.certificate_iff hs hd _ P e σ he sys ord (lower_transfer hd h.lower _) h.common).mp hc

variable {I : Type} [Fintype I] [DecidableEq I] {b : I → Fin n}
    {ρ : Fin n → Option I} {ε : ℤ} {l : Series r T}

theorem Prepared.leading_budget {δ : Fin n → MvPolynomial (Fin n) k}
    (h : l.Prepared F p s d b ρ δ)
    (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d)
    (hδ : ∀ i, (δ i).totalDegree ≤ 1) (i : I) (hε : -1 ≤ ε ∧ ε ≤ 1) :
    Budget (fun c => MvPolynomial.eval (point δ c)
      (WScaling.Polynomial.normalized (change p (b i) ε) (step d (b i) ε s).mu F 0) ≠ 0)
      (n*d) := by
  unfold Series.Prepared at h
  have hu := h.unit_value i hε
  rw [l.after_raised hs hd h.stage.margin _ hε] at hu
  have ho := l.specialize_budget (eval₂Hom C (l.liftChart δ)
    (profile T (change p (b i) ε) (step d (b i) ε s).mu (MvPolynomial.map l.base F)))
  apply (ho.weaken ((affine_degree _ _ (l.lifted_affine hδ)).trans
    (l.profile_total hd _ _))).mono
  intro c hc
  rw [l.specialize_eval] at hc
  apply (l.profile_value (step_valid _ hs (terms_bounded hd) hε h.stage.margin) _).mp
  exact hc.trans hu

end WScaling.Change.Series

end

/-!
# Descending a certificate through a ramified time parameter

If the underlying table has coefficients only at multiples of q,
every attained group order is a multiple of q. A certificate on the
larger precision table therefore descends exactly, including the
ordinary response matrices. The argument works when q is divisible
by the field characteristic.
-/

noncomputable section
namespace WSlope.Param

open Global Polynomial

variable {P Q q s d : Nat} {μ σ ι K : Type}

section Ring

variable [CommRing K] {B : Slice P σ K} {D : Slice Q σ K}

theorem Stretched.order_dvd (h : Stretched q B D) (hq : 0 < q) (f : Test σ K)
    (m : ℕ) (hm : (atCenter D f).coeff m ≠ 0) : q ∣ m := by
  by_contra hn
  rw [h.center hq,coeff_expand hq,if_neg hn] at hm
  exact hm rfl

theorem Stretched.lower_down (h : Stretched q B D) (hq : 0 < q)
    {f : ι → Test σ K} {ord : ι → ℕ} (hl : LowerAt D f ord) :
    LowerAt B f (fun i => ord i / q) := by
  intro i m hm
  have hm' : m*q < ord i :=
    (Nat.mul_lt_mul_of_pos_right hm hq).trans_le (Nat.div_mul_le_self _ _)
  have he := hl i _ hm'
  rw [h.center hq,coeff_expand_mul hq] at he
  exact he

end Ring

variable [Field K] [Fintype μ] [DecidableEq μ]
    {A : Full P d μ K} {B : Full Q d μ K}

theorem Stretched.orders_down (h : Stretched q A B) (hq : 0 < q)
    {sys : System s d ι K} {e : Block s μ} {ord : ι → ℕ}
    (hc : CertifiedAt sys B e ord) (i : ι) : q ∣ ord i := by
  obtain ⟨j,hj,hv⟩ := hc.attained i
  rw [← hc.common i j hj]
  exact (h.block e).order_dvd hq (sys.tests j) (ord j) hv

theorem Stretched.certified_at_down (h : Stretched q A B) (hq : 0 < q)
    {sys : System s d ι K} {e : Block s μ} {ord : ι → ℕ}
    (hc : CertifiedAt sys B e ord) :
    CertifiedAt sys A e (fun i => ord i / q) := by
  have he := (h.block e).response hq sys.tests (fun i => ord i / q)
  have ho : (fun i => ord i / q * q) = ord :=
    funext fun i => Nat.div_mul_cancel (h.orders_down hq hc i)
  rw [ho] at he
  refine ⟨(h.formal.block e).lower_down hq hc.lower,
    fun i j hij => congrArg (·/q) (hc.common i j hij),?_,?_⟩
  · rw [← he]
    exact hc.attained
  · rw [← he]
    exact hc.good

theorem Stretched.certified_down [Fintype ι] (h : Stretched q A B) (hq : 0 < q)
    {f : ι → Test (Local s d) K} (hc : Certified (canonical Q f) B) :
    Certified (canonical P f) A := by
  refine ⟨⟨testDegree (Raw.boxTests f),le_rfl,testDegree_bound _⟩,?_⟩
  intro e
  obtain ⟨ord,ho⟩ := hc.2 e
  have hh := h.certified_at_down hq ho
  exact ⟨_,hh.lower,hh.common,hh.attained,hh.good⟩

end WSlope.Param

end

/-!
# Polynomial rows after displacing a subset outside a block

The coefficient vector on all labels is viewed as a vector indexed by
the local block. Its entries are polynomials in the other labels. Each
coordinate outside the selected carrier is evaluated at zero.
-/

noncomputable section
namespace WSlope.Global

open MvPolynomial
open scoped Classical

variable {s d : Nat} {μ K : Type} [Fintype μ] [DecidableEq μ] [CommRing K]

def splice (e : Block s μ) (a : Local s d) (v : Exponents μ d) : Exponents μ d :=
  fun i => if i ∈ Set.range e then insertLocal e a i else v i

def outside (e : Block s μ) (u : Exponents μ d) : Exponents μ d :=
  fun i => if i ∈ Set.range e then 0 else u i

omit [Fintype μ] in
theorem splice_self (e : Block s μ) (u : Exponents μ d) :
    splice e (u ∘ e) (outside e u) = u := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    simp [splice,insertLocal_apply]
  · simp [splice,outside,h]

def externalRows (e : Block s μ) (T : Finset μ) (V : Exponents μ d → K) (a : Local s d) :=
  pack (box μ d) fun v =>
    if supp v ⊆ T ∧ (∀ j, v (e j) = 0) then V (splice e a v) else 0

theorem external_recover (e : Block s μ) (V : Exponents μ d → K) (u : Exponents μ d) :
    coeff (box μ d (outside e u)) (externalRows e (supp u) V (u ∘ e)) = V u := by
  rw [externalRows,pack_coeff,if_pos,splice_self]
  constructor
  · intro i hi
    by_cases h : i ∈ Set.range e
    · simp [outside,h] at hi
    · simpa [outside,h] using hi
  · intro j
    simp [outside]

end WSlope.Global

end

/-!
# High support positions are determined by lower positions

Choose a nonzero coefficient of least support. Project the whole table
onto a block of s labels in its support, keeping the remaining labels
of that support as polynomial coordinates. Every proper row vanishes
by minimality. Detection on this block causes a contradiction.
-/

noncomputable section
namespace WSlope.Global

open MvPolynomial
open scoped Classical

variable {s d : Nat} {μ K : Type} [Fintype μ] [DecidableEq μ] [CommRing K]

omit [Fintype μ] in
theorem splice_local (e : Block s μ) (a : Local s d) (v : Exponents μ d) (j : Fin s) :
    splice e a v (e j) = a j := by simp [splice]

theorem splice_card (e : Block s μ) (a : Local s d) (v : Exponents μ d)
    {T : Finset μ} (he : ∀ j, e j ∈ T) (hv : supp v ⊆ T) (ha : Known s d a) :
    (supp (splice e a v)).card < T.card := by
  obtain ⟨j,hj⟩ := ha
  have hz : a j = 0 := Fin.ext hj
  refine Finset.card_lt_card ⟨?_,?_⟩
  · intro i hi
    by_cases h : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := h
      exact he l
    · exact hv (by simpa [splice,h] using hi)
  · intro hs
    have hh := hs (he j)
    simp [splice_local,hz] at hh

theorem proper_vanish (e : Block s μ) (T : Finset μ) (V : Exponents μ d → K)
    (he : ∀ j, e j ∈ T) (hm : ∀ u, (supp u).card < T.card → V u = 0) :
    Supported (Known s d) (externalRows e T V) := by
  intro a ha
  rw [externalRows,pack]
  apply Finset.sum_eq_zero
  intro v _
  split
  · rename_i hv
    rw [hm _ (splice_card e a v he hv.1 ha),map_zero]
  · rw [map_zero]

def DetectsRows (s : Nat) (V : Exponents μ d → K) : Prop :=
  ∀ (e : Block s μ) (T : Finset μ), (∀ j, e j ∈ T) →
    Supported (Known s d) (externalRows e T V) → externalRows e T V = 0

theorem high_zero {V : Exponents μ d → K} (hd : DetectsRows s V)
    (hl : ∀ u, (supp u).card ≤ s → V u = 0) : V = 0 := by
  by_contra hn
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  let B := Finset.univ.filter (fun a => V a ≠ 0)
  have hm (a) : a ∈ B ↔ V a ≠ 0 := by simp [B]
  obtain ⟨u,hu,hmin⟩ := B.exists_min_image (fun a => (supp a).card) ⟨v,(hm v).mpr hv⟩
  have hne := (hm u).mp hu
  have hh : s ≤ (supp u).card := le_of_not_gt fun h => hne (hl _ h.le)
  obtain ⟨L,_,hL,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _) (Nat.zero_le _) hh
  let w := (Finset.equivFinOfCardEq hc).symm
  let e : Block s μ := w.toEmbedding.trans (Function.Embedding.subtype (· ∈ L))
  have he : ∀ j, e j ∈ supp u := fun j => hL (w j).property
  have hs : ∀ a, (supp a).card < (supp u).card → V a = 0 :=
    fun a ha => Classical.byContradiction fun h => (not_le_of_gt ha) (hmin a ((hm a).mpr h))
  have hz := hd e _ he (proper_vanish e (supp u) V he hs)
  apply hne
  rw [← external_recover e V u,hz]
  exact coeff_zero _

end WSlope.Global

end
