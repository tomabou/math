import WeightedEdmonds.Scaling.Parameters

/-!
# Full-chart bounds from numerical certificates on a bounded grid

A chart variable or noise variable has degree at most d after
substitution into any one observed row. Thus d B + 1 grid elements
are sufficient for a test of degree B, also over a finite residue field.
-/

noncomputable section
namespace WSlope.High

open MvPolynomial Weighted.Gauss WeightedCube.Carrier WScaling.Change

variable {Ω I K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {a T : K}

theorem at_noisy (Y : I → MvPolynomial Ω K) (a : K) (f : MvPolynomial I K)
    (x : Ω ⊕ I → K) :
    MvPolynomial.eval x (aeval (noisy Y a) f) =
      MvPolynomial.eval (x ∘ Sum.inr) (WScaling.Change.noise (RingHom.id K)
        (MvPolynomial.eval (x ∘ Sum.inl) ∘ Y) a f) := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [aeval_C,MvPolynomial.algebraMap_eq,eval_C,noise_C,eval_C]; rfl
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X _ i hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul,aeval_X,noise_X,Weighted.Gauss.noisy,
      map_add,map_add,map_mul,map_mul,eval_C,eval_C,eval_C,eval_X,eval_X,eval_rename]
    rfl

theorem universal_disc [Fintype Ω] [Fintype I] {d B : ℕ}
    (l : Series r T) (hd : 1 ≤ d) (R : Finset k) (hR : d * B < R.card)
    (Y : I → MvPolynomial Ω K) (hy : ∀ j i, degreeOf j (Y i) ≤ d)
    (f : MvPolynomial I K) (hf : f.totalDegree ≤ B)
    (h : ∀ c, disc (Gauge.ofVal u) (RingHom.id K) (l.specialize c ∘ Y) a f ≤ 1) :
    disc ((Gauge.ofVal u).poly Ω) C Y a f ≤ 1 := by
  rw [gauss_noisy]
  obtain ⟨x,_,hx⟩ := (open_value r (aeval (noisy Y a) f)
    (fun j => degree_at _ (noisy_degree _ _ hd hy j) _ hf)).grid R hR l.constants l.lift
  rw [← hx,at_noisy]
  exact (eval_le_norm u _ ((l.constants ∘ x) ∘ Sum.inr)).trans (h (x ∘ Sum.inl))

end WSlope.High

end

/-!
# The same block observations for a nested set of labels

There are two natural ways to extract the block. One computes all
coefficients on a larger label set and retains only the selected block.
The other displaces those labels directly in the original polynomial.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier WScaling.Change
open scoped Classical

variable {n s d : ℕ} {A : Finset (Fin n)} {K R : Type} [CommRing K] [CommRing R]

def flatten (e : Block s A) : Block s (Fin n) :=
  e.trans (Function.Embedding.subtype (· ∈ A))

theorem trim_variable (e : Block s A) (i : A) :
    trim e (X i : MvPolynomial A R) = mask (blockLabels (flatten e)) i.val := by
  rw [trim,eval₂Hom_X']
  split
  · next h =>
      have he : (flatten e) h.choose = i.val := congrArg Subtype.val h.choose_spec
      rw [mask,← he,(blockLabels_spec (flatten e)).left]
  · next h =>
      have hz : blockLabels (flatten e) i.val = none := by
        unfold blockLabels
        split
        · next hi => exact (h ⟨hi.choose,Subtype.ext hi.choose_spec⟩).elim
        · rfl
      rw [mask,hz]

theorem trim_mask (e : Block s A) (i : Fin n) :
    trim e (fill (label A) X i : MvPolynomial A R) = mask (blockLabels (flatten e)) i := by
  by_cases h : i ∈ A
  · simpa [fill,label_of_mem A h] using (trim_variable (R := R) e ⟨i,h⟩)
  have hn : i ∉ Set.range (flatten e) := by
    rintro ⟨j,rfl⟩
    exact h (e j).property
  simp [fill,label,h,mask,blockLabels,hn]

theorem trim_chart (e : Block s A) (φ : K →+* R) (x : Fin n → R)
    (G : MvPolynomial (Fin n) K) :
    trim e (localize (label A) x (MvPolynomial.map φ G)) =
      chart φ x (blockLabels (flatten e)) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [localize,trim,chart_C]
  | add _ _ hf hg => rw [map_add,map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,map_mul,hf,map_mul,map_X,chart_X]
    have hi : localize (label A) x (X i) = C (x i) + fill (label A) X i := eval₂Hom_X' _ _ _
    rw [hi,map_add,trim_mask]
    simp [trim]

theorem data_block [Nontrivial R] (e : Block s A) (φ : K →+* R) (x : Fin n → R)
    (G : MvPolynomial (Fin n) K) (hG : Bounded d G) :
    (fun i : Local s d => data A d x (MvPolynomial.map φ G) (.inl (insertLocal e i))) =
      WScaling.Change.observe φ x (blockLabels (flatten e)) G (WSlope.box (Fin s) d) := by
  funext i
  rw [WScaling.Change.observe,← trim_chart,trim_coeff e i x _ (hG.map φ)]

end WSlope.High

end

/-!
# Concrete numerical observations in the normalized weight profile
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Carrier Weighted.Gauss WScaling.Change WScaling.Polynomial
open scoped Classical

variable {n s d : ℕ} {A : Finset (Fin n)} {K k Γ : Type} [Field K] [Field k]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ} {r : Data u k} {T : K}

theorem sample_at (G : Poly n K) (hG : WeightedCube.Table.Bounded d G) (e : Block s A)
    (b z : Fin n → K) :
    MvPolynomial.eval z ∘ blockPoint e Finset.univ d b G =
      WScaling.Change.observe (RingHom.id K) (b + z)
        (blockLabels (flatten e)) G (WSlope.box (Fin s) d) := by
  have he : blockPoint e Finset.univ d b G =
      WScaling.Change.observe C (WeightedCube.Table.point (active Finset.univ) b)
        (blockLabels (flatten e)) G (WSlope.box (Fin s) d) :=
    data_block e _ _ _ hG
  have hc : (MvPolynomial.eval z).comp C = RingHom.id K := RingHom.ext fun c => eval_C c
  have hp : MvPolynomial.eval z ∘ WeightedCube.Table.point (active Finset.univ) b = b + z := by
    funext i
    simp [active_point]
  rw [he,observe_natural _ hc,hp]

variable (l : Series r T) {F : Poly n k} (p : WScaling.Weight n) (v : WScaling.State n k)
    (hd : ∀ i, degreeOf i F ≤ d) (e : Block s A) (θ : Fin n → k)

def actual (l : Series r T) (F : Poly n k) (p : WScaling.Weight n) (v : WScaling.State n k) :=
  profile T p v.mu (MvPolynomial.map l.base F)

include hd in
theorem actual_degree : WeightedCube.Table.Bounded d (actual l F p v) :=
  fun i => (profile_degree l.nz _ _ _ _).trans ((degree_map_le _ _ _).trans (hd i))

include hd in
theorem sample_series (z : Fin n → k) :
    l.specialize z ∘ ambient (l.constants ∘ θ) (actual l F p v) e d =
      l.input F p v (θ+z) (blockLabels (flatten e)) d := by
  have he : l.base ∘ (θ+z) = l.base ∘ θ + l.base ∘ z := funext fun _ => map_add _ _ _
  rw [Series.input,he]
  exact sample_at _ (actual_degree l p v hd) e (l.base ∘ θ) (l.base ∘ z)

include hd in
theorem sample_zero :
    MvPolynomial.eval 0 ∘ ambient (l.constants ∘ θ) (actual l F p v) e d =
      l.input F p v θ (blockLabels (flatten e)) d := by
  have he := sample_series l p v hd e θ 0
  rw [add_zero,Series.specialize,show l.base ∘ (0 : Fin n → k) = 0 from
    funext fun _ => map_zero _] at he
  exact he

end WSlope.High

end

/-!
# Ordinary WSlope certificates imply the physical numerical conditions

The chart has all displacements free. A finite grid certifies the
whole-chart bound, while the minor is obtained at the single stored
center. Both use the same probes, with the original orders removed.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Carrier Weighted.Gauss WScaling.Change WScaling.Polynomial
open scoped Classical

variable {n s d B P : ℕ} {A : Finset (Fin n)} {K k Γ ι I : Type} [Field K] [Field k]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ} {r : Data u k} {T : K}

theorem map_degree (l : Series r T) (f : Test I k) :
    (MvPolynomial.map l.base f).totalDegree = f.totalDegree := by
  rw [totalDegree,totalDegree,support_map_of_injective _ l.base.injective]

theorem scaled_degree (l : Series r T) (f : Test I k) (m : ℕ) :
    (l.scaled f m).totalDegree ≤ f.totalDegree := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,map_degree,zero_add]

variable (l : Series r T) {F : Poly n k} {p : WScaling.Weight n} {v : WScaling.State n k}
    (hv : WScaling.Valid (terms F) p v) (hd : ∀ i, degreeOf i F ≤ d)
    (e : Block s A) {θ : Fin n → k} {sys : System s d ι k} {ord : ι → ℕ}
    (h : CertifiedAt sys (stateAt F p v P d θ) (flatten e) ord)

include hv hd h in
theorem at_block (z : Fin n → k) (i : ι) :
    disc (Gauge.ofVal u) (RingHom.id K)
      (l.input F p v z (blockLabels (flatten e)) d) (T^P) (l.probes sys.tests ord i) ≤ 1 := by
  have hh := lower_origin (lower_transfer (sys := sys) hd h.lower z)
  unfold Series.input
  rw [l.observe_match hv hd (blockLabels_spec (flatten e)) z P]
  exact l.probes_integral _ _ _ hh i

include hv hd h in
theorem probe_whole (h1 : 1 ≤ d) (hB : ∀ i, (sys.tests i).totalDegree ≤ B)
    (R : Finset k) (hR : d * B < R.card) (i : ι) :
    disc ((Gauge.ofVal u).poly (Fin n)) C
      (ambient (l.constants ∘ θ) (actual l F p v) e d) (T^P) (l.probes sys.tests ord i) ≤ 1 := by
  apply universal_disc l h1 R hR _ _ _ ((scaled_degree l _ _).trans (hB i))
  · intro z
    rw [sample_series l p v hd e θ z]
    exact at_block l hv hd e h _ i
  · intro j m
    exact sample_degree A Finset.univ d _ _ h1 (actual_degree l p v hd)
      j (.inl (insertLocal e m))

include hv hd h in
theorem probe_rank :
    MinorAt (Gauge.ofVal u) (gradient (RingHom.id K)
      (MvPolynomial.eval 0 ∘ ambient (l.constants ∘ θ) (actual l F p v) e d) (T^P)
      (l.probes sys.tests ord) (missing (Known s d))) 1 := by
  rw [sample_zero l p v hd e θ]
  exact ((l.certificate_iff hv hd θ P _ _ (blockLabels_spec (flatten e)) sys ord
    h.lower h.common).mpr h).2

end WSlope.High

end

/-!
# Left and right bounds for probes on a ramified mesh

The discrete field contains the unnormalized probe and the underlying
chart. No arithmetic property is required of the factor by which the
probe is normalized. The precision after rounding may equal the last
right endpoint.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss WScaling.Change WScaling.Change.Search
open WeightedCube.Carrier
open scoped Classical

variable {K k Γ I U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {H N j : ℕ}

theorem mesh_pair (l : Series r T) (H : ℕ) (hj : j < N) :
    ∃ left right : K, u (edge T N) ≤ u right ∧ u right < u (T ^ (2*j+1)) ∧
      u (T ^ (2*j+1)) < u left ∧
      Safe u (l.ramified H).emb.fieldRange H (T ^ (2*j+1)) left ∧
      Safe u (l.ramified H).emb.fieldRange H (T ^ (2*j+1)) right := by
  have hp := u.pos_iff.mpr l.nz
  have he : u (T ^ (2*j+1)) = u T ^ (2*(j:ℤ)+1) := by
    rw [map_pow,← zpow_natCast]
    simp
  refine ⟨edge T j,edge T (j+1),?_,?_,?_,?_,?_⟩
  · rw [edge_value,edge_value,zpow_le_zpow_iff_right_of_lt_one₀ hp l.small]
    omega
  · rw [edge_value,he,zpow_lt_zpow_iff_right_of_lt_one₀ hp l.small]
    omega
  · rw [edge_value,he,zpow_lt_zpow_iff_right_of_lt_one₀ hp l.small]
    omega
  · exact Mesh.factorial_safe (l.mesh_discrete H) hp l.small he
      (edge_value _ _ _) le_rfl (by omega)
  · exact Mesh.factorial_safe (l.mesh_discrete H) hp l.small he
      (edge_value _ _ _) (by omega) (by omega)

theorem probe_over (l : Series r T) (H : ℕ) (f : Test I k) :
    Over (l.ramified H).emb.fieldRange (MvPolynomial.map l.base f) := by
  apply Over.of_coeff
  intro m
  rw [coeff_map]
  exact (l.ramified H).mem_base _

theorem mesh_edges (l : Series r T) (hj : j < N)
    {Y : I → MvPolynomial U K} (hy : ∀ i, Over (l.ramified H).emb.fieldRange (Y i))
    (f : Test I k) (hf : f.totalDegree ≤ H) (m : ℕ)
    (h : disc ((Gauge.ofVal u).poly U) C Y (T ^ (2*j+1)) (l.scaled f m) ≤ 1) :
    ∃ left right : K, ∃ b : ℕ, u (edge T N) ≤ u right ∧ u right < u (T ^ (2*j+1)) ∧
      u (T ^ (2*j+1)) < u left ∧
      disc ((Gauge.ofVal u).poly U) C Y left
        (C ((T ^ (2*j+1) / left)^b) * l.scaled f m) ≤ 1 ∧
      disc ((Gauge.ofVal u).poly U) C Y right
        (C ((T ^ (2*j+1) / right)^b) * l.scaled f m) ≤ 1 := by
  obtain ⟨left,right,hr,hrm,hml,hl',hr'⟩ := mesh_pair l H hj
  rw [gauss_noisy] at h
  have hd := (map_degree l f).le.trans hf
  obtain ⟨b,_,hb⟩ := automatic_edges (r := r) (a := T ^ (2*j+1)) (z := (T ^ m)⁻¹)
    hy (probe_over l H f) hd h
  have hpos := (u.pos_iff.mpr (pow_ne_zero (2*N) l.nz)).trans_le hr
  refine ⟨left,right,b,hr,hrm,hml,?_,?_⟩ <;> rw [gauss_noisy]
  · exact hb left (u.pos_iff.mp ((hpos.trans hrm).trans hml)) hl'
  · exact hb right (u.pos_iff.mp hpos) hr'

end WSlope.High

end

/-!
# A physical family for each odd representative

The input is the previous WSlope certificate at the indicated precision.
The test degree is bounded by both the ambient row budget and the mesh
height. Only the unshifted weight profile needs to be over the discrete
field. All other bounds and all masks are supplied by the construction.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss WScaling.Change WScaling.Change.Search
    WScaling.Polynomial WeightedCube.Carrier
open scoped Classical

variable {K k Γ ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {H N j n s d B : ℕ}
    {F : Poly n k} {p : WScaling.Weight n} {v : WScaling.State n k}
    {sys : System s d ι k} {θ : Fin n → k}

variable (l : Series r T) (hv : WScaling.Valid (terms F) p v)
    (hd : ∀ i, degreeOf i F ≤ d) (h1 : 1 ≤ d)
    (R : Finset k) (hR : d * B < R.card)
    (hB : ∀ i, (sys.tests i).totalDegree ≤ B)
    (hH : ∀ i, (sys.tests i).totalDegree ≤ H)
    (ha : Over (l.ramified H).emb.fieldRange (actual l F p v))
    (A : Finset (Fin n))

include ha in
theorem ambient_over (θ : Fin n → k) (e : Block s A) (i : Local s d) :
    Over (l.ramified H).emb.fieldRange
      (ambient (l.constants ∘ θ) (actual l F p v) e d i) :=
  samples_over A Finset.univ d (l.base ∘ θ) _ _ ha
    (fun _ => (l.ramified H).mem_base _) (.inl (insertLocal e i))

def certified_physical (hj : j < N) (ord : Block s (Fin n) → ι → ℕ)
    (h : ∀ e, CertifiedAt sys (stateAt F p v (2*j+1) d θ) e (ord e)) :
    Physical s ι u A (l.constants ∘ θ) (actual l F p v) d
      (T ^ (2*j+1)) (edge T N) B where
  f e := l.probes sys.tests (ord (flatten e))
  degree _ i := (scaled_degree l _ _).trans (hB i)
  whole e i := probe_whole l hv hd e (h _) h1 hB R hR i
  edges e i := mesh_edges l hj (ambient_over l ha A θ e) (sys.tests i) (hH i)
    (ord (flatten e) i) (probe_whole l hv hd e (h _) h1 hB R hR i)
  rank e := probe_rank l hv hd e (h _)

end WSlope.High

end
