import WeightedEdmonds.Cube.Profiles
import WeightedEdmonds.Local.Degree
import WeightedEdmonds.Scaling.Search

/-!
# Exact descent of all certificates on a stretched weighted state

The support state is used only to identify the formal polynomial. The
relation between the two truncated coefficient arrays is proved at every
monomial, even without any assumption on the support state.
-/

noncomputable section
namespace WScaling.Change.Schedule

open MvPolynomial WScaling.Polynomial WScaling.Interface WSlope WSlope.Global WSlope.Param

variable {n d s P q : ℕ} {k ι : Type} [Field k]
    {F : Poly n k} {p : Weight n} {v : State n k} {θ : Fin n → k}

theorem current_stretched (F : Poly n k) (p : Weight n) (m : ℤ) (P : ℕ)
    {q : ℕ} (hq : 0 < q) :
    Stretched q (current F p m P)
      (current F (weights q p) ((q : ℤ)*m) (q*P)) := by
  have hn : (q : ℤ) ≠ 0 := by omega
  refine ⟨Nat.mul_comm _ _,?_,?_⟩
  · intro i j hij
    have he : (j.val : ℤ) = q * (i.val : ℤ) := by
      rw [hij,Nat.cast_mul,mul_comm]
    apply MvPolynomial.ext
    intro a
    change coeff a (WScaling.Polynomial.normalized (weights q p) ((q:ℤ)*m) F j.val) =
      coeff a (WScaling.Polynomial.normalized p m F i.val)
    have hc : (q:ℤ)*(dot p a-m) = (j.val:ℤ) ↔ dot p a-m = (i.val:ℤ) := by
      rw [he]
      exact ⟨fun hg => mul_left_cancel₀ hn hg,fun hg => congrArg ((q:ℤ) * ·) hg⟩
    unfold weights
    rw [normalized_coeff,normalized_coeff,dot_scale,← mul_sub]
    exact if_congr hc rfl rfl
  · intro j hj
    apply MvPolynomial.eq_zero_iff.mpr
    intro a
    change coeff a (WScaling.Polynomial.normalized (weights q p) ((q:ℤ)*m) F j.val) = 0
    unfold weights
    rw [normalized_coeff,dot_scale,← mul_sub]
    split
    · next ht =>
      have hh : (q : ℤ) ∣ (j.val : ℤ) := ⟨_,ht.symm⟩
      exact (hj (by exact_mod_cast hh)).elim
    · rfl

theorem state_stretched (F : Poly n k) (p : Weight n) (v : State n k) (P d : ℕ)
    (θ : Fin n → k) {q : ℕ} (hq : 0 < q) :
    Stretched q (stateAt F p v P d θ)
      (stateAt F (weights q p) (stretch q F p v) (q*P) d θ) :=
  (current_stretched F p v.mu P hq).table d θ

theorem canonical_lower [Fintype ι] (hq : 0 < q)
    {f : ι → Test (Local s d) k}
    (h : Certified (canonical (q*P) f)
      (stateAt F (weights q p) (stretch q F p v) (q*P) d θ)) :
    Certified (canonical P f) (stateAt F p v P d θ) :=
  (state_stretched F p v P d θ hq).certified_down hq h

end WScaling.Change.Schedule

end

/-!
# Retrieving the current half-steps from the reserved binary schedule

The last frequency index selects exactly the odd representatives of
the current mesh. The final slot selects the original endpoint. After
descent all orders are ordinary integers in the corresponding time
variable.
-/

noncomputable section
namespace WScaling.Change.Schedule

open MvPolynomial WScaling.Polynomial WScaling.Interface WSlope WSlope.Global WSlope.Param

variable {n d s P q r H M : ℕ} {k ι : Type} [Field k] [Fintype ι]
    {F : Poly n k} {p : Weight n} {v : State n k} {θ : Fin n → k}
    {f : ι → Test (Local s d) k}

theorem successive (q b P d : ℕ) (F : Poly n k) (p : Weight n)
    (v : State n k) (θ : Fin n → k) :
    stateAt F (weights (q*b) p) (stretch (q*b) F p v) P d θ =
      stateAt F (weights q (weights b p)) (stretch q F (weights b p) (stretch b F p v)) P d θ := by
  have hw : weights (q*b) p = weights q (weights b p) := by
    funext i
    simp [weights,Nat.cast_mul,mul_assoc]
  simp only [stateAt,stretch,hw,Nat.cast_mul,mul_assoc]

theorem canonical_successive {b : ℕ} (hq : 0 < q)
    (hc : Certified (canonical (q*P) f)
      (stateAt F (weights (q*b) p) (stretch (q*b) F p v) (q*P) d θ)) :
    Certified (canonical P f) (stateAt F (weights b p) (stretch b F p v) P d θ) := by
  rw [successive] at hc
  exact canonical_lower hq hc

theorem tick_mesh {N : ℕ} (hM : H.factorial * N ≤ M) (r : ℕ)
    (j : Fin (H.factorial*N)) :
    tick H N ((Fin.last r,⟨j.val,by omega⟩) : Samples r M) = 2^r*(2*j.val+1) := by
  change min (2^r*(2*j.val+1)) (2^r*(2*H.factorial)*N) = _
  apply min_eq_left
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Scheduled.midpoints (hc : Scheduled f F p v θ H r M)
    (hM : H.factorial*v.prec.toNat ≤ M)
    (j : Fin (H.factorial*v.prec.toNat)) :
    Certified (canonical (2*j.val+1) f)
      (stateAt F (weights (2*H.factorial) p) (stretch (2*H.factorial) F p v)
        (2*j.val+1) d θ) := by
  have he := hc ((Fin.last r,⟨j.val,by omega⟩) : Samples r M)
  dsimp only at he
  rw [tick_mesh hM r j,frequency] at he
  exact canonical_successive (pow_pos (by decide) _) he

end WScaling.Change.Schedule

end

/-!
# Pivot positions of the actual observation tuple

The raw coordinates are lower positions for every positive block size.
A coefficient row is lower exactly when its index has support at most s.
The order used here is any order placing these positions first.
-/

noncomputable section
namespace WSlope.High

open Global Weighted.Pivot WeightedCube.Carrier.Slot

variable {s d : Nat} {Ω K : Type} [LinearOrder Ω] [Field K] {A : Finset Ω}
variable {W : Submodule K (Entry (n := d) A → K)}

theorem determined (hs : 0 < s) (hd : ∀ V ∈ W, DetectsRows s (V ∘ Sum.inl)) :
    ∀ V ∈ W, (∀ i ∈ lower A d s, V i = 0) → V = 0 := by
  intro V hv hl
  have he : V ∘ Sum.inl = 0 := high_zero (hd V hv)
    (fun a ha => hl _ ((inl_lower A s a).mpr ha))
  funext i
  cases i with
  | inl a => exact congrFun he a
  | inr j => exact hl _ (raw_lower A hs j)

end WSlope.High

end

/-!
# A translating line gives the ordinary response

Over an infinite field every direction that preserves a polynomial at
every scalar multiple lies in the kernel of its ordinary differential.
Response injectivity at one specialization implies injectivity over
the integral domain of the external displacement parameters.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial

variable {σ ι K R : Type} [Field K]

theorem line_value (g : Test σ K) (v u : σ → K) (c : K) :
    ((along (affine v) g).map (eval u)).eval c = eval (u + c • v) g := by
  induction g using MvPolynomial.induction_on with
  | C x => simp [along_C]
  | add f g hf hg => simp only [map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg]
  | mul_X g j hg =>
    simp only [map_mul,Polynomial.map_mul,Polynomial.eval_mul,hg,along_X,eval_X]
    simp [affine]
    exact Or.inl (mul_comm _ _)

variable [Infinite K]

theorem line_zero (g : Test σ K) (v : σ → K)
    (h : ∀ u : σ → K, ∀ c : K, eval (u + c • v) g = eval u g) : tangent g v = 0 := by
  apply MvPolynomial.funext
  intro u
  have he : (along (affine v) g).map (eval u) = Polynomial.C (eval u g) := by
    apply Polynomial.funext
    intro c
    rw [line_value,h,Polynomial.eval_C]
  rw [tangent,← Polynomial.coeff_map,he,map_zero]
  simp

variable [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]

omit [Infinite K] in
theorem good_specializes {known : σ → Prop} (ψ : R →+* K) (g : ι → Test σ R)
    (hg : Good known (mapTests ψ g)) : Good known g := by
  classical
  obtain ⟨row,expo,h⟩ := exists_minor known _ hg
  have hn : (systemMatrix known row expo g).det ≠ 0 := by
    intro hz
    apply h.ne_zero
    rw [← map_system_det,hz,map_zero]
  intro V hv he i
  have hz := pathNumerators known row expo g V hv
  have hs : selectRhs known row expo (response g V) = 0 := by
    funext j
    rw [selectRhs,response,he,coeff_zero]
    rfl
  rw [hs,Matrix.mulVec_zero] at hz
  by_cases hi : known i
  · exact hv i hi
  · have heq := congrFun hz.symm (⟨i,hi⟩ : Missing known)
    exact (mul_eq_zero.mp heq).resolve_left hn

end WSlope.High

end

/-!
# Projection onto the block is linear and split surjective

Polynomials and values may be over different coefficient rings. Extending
the block coefficients by zero outside the block gives a right inverse
simultaneously at all displacements.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial
open scoped Classical

variable {s d : Nat} {μ K E : Type} [Fintype μ] [DecidableEq μ] [CommRing K] [CommRing E]

abbrev Observation (μ : Type) (d : Nat) := Exponents μ d ⊕ μ

def supportLift (e : Block s μ) (u : Local s d → K) : Observation μ d → K :=
  Sum.elim (fun a => if ∀ i ∉ Set.range e, a i = 0 then u (a ∘ e) else 0) (fun _ => 0)

theorem extRows_map (e : Block s μ) (T : Finset μ) (V : Exponents μ d → K)
    (φ : K →+* E) (a : Local s d) :
    MvPolynomial.map φ (externalRows e T V a) = externalRows e T (φ ∘ V) a := by
  simp only [externalRows,pack,map_sum,map_monomial,Function.comp_apply,apply_ite φ,map_zero]

theorem extRows_shift (e : Block s μ) (T : Finset μ) (U V : Exponents μ d → K)
    (c : K) (a : Local s d) :
    externalRows e T (U + c • V) a =
      externalRows e T U a + C c * externalRows e T V a := by
  simp only [externalRows,pack,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split
  · simp [C_mul_monomial]
  · simp

theorem lift_at_zero (e : Block s μ) (u : Local s d → K) (a : Local s d) :
    supportLift e u (Sum.inl (splice e a 0)) = u a := by
  have hs : ∀ i ∉ Set.range e, splice e a 0 i = 0 := by
    intro i hi
    simp [splice,hi]
  simp only [supportLift,Sum.elim_inl,if_pos hs,show splice e a 0 ∘ e = a from funext (splice_local _ _ _)]

theorem extRows_lift (e : Block s μ) (T : Finset μ) (u : Local s d → K) (a : Local s d) :
    externalRows e T (supportLift e u ∘ Sum.inl) a = C (u a) := by
  rw [externalRows,pack,Fintype.sum_eq_single 0]
  · have hb : box μ d 0 = 0 := by ext i; simp [box]
    simp [lift_at_zero,hb]
  intro v hv
  split
  · rename_i hh
    have hn : ¬ ∀ i ∉ Set.range e, splice e a v i = 0 := by
      intro h
      apply hv
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        exact hh.2 j
      · simpa [splice,hi] using h i hi
    simp only [Function.comp_apply,supportLift,Sum.elim_inl,if_neg hn,map_zero]
  · simp

end WSlope.High

end

/-!
# Coefficient identities for the third group

A local row with polynomial dependence on the exterior displacement
is evaluated at the projected observation vector. Its coefficients in
the displacement variables are the scalar equations of the third group.
The raw rows in the observation tuple are left untouched.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial

variable {s d : Nat} {μ σ K E : Type} [Fintype μ] [DecidableEq μ] [Field K] [Field E]

def law (e : Block s μ) (T : Finset μ) (g : Test (Local s d) (MvPolynomial μ E)) :
    MvPolynomial μ (MvPolynomial (Observation μ d) E) :=
  eval₂Hom (MvPolynomial.map C)
    (externalRows e T (fun a => X (Sum.inl a))) g

def over (K : Type) [Field K] [Algebra E K] (g : Test σ (MvPolynomial μ E)) :
    Test σ (MvPolynomial μ K) :=
  MvPolynomial.map (MvPolynomial.map (algebraMap E K)) g

variable [Algebra E K]

theorem law_at (e : Block s μ) (T : Finset μ) (g : Test (Local s d) (MvPolynomial μ E))
    (V : Observation μ d → K) :
    MvPolynomial.map (aeval V : MvPolynomial (Observation μ d) E →ₐ[E] K).toRingHom
        (law e T g) =
      eval (externalRows e T (V ∘ Sum.inl)) (over K g) := by
  let φ := (aeval V : MvPolynomial (Observation μ d) E →ₐ[E] K).toRingHom
  have hm : (MvPolynomial.map φ).comp
      (MvPolynomial.map (C (σ := Observation μ d)) (σ := μ)) =
      MvPolynomial.map (algebraMap E K) := by
    apply RingHom.ext
    intro h
    rw [RingHom.comp_apply,map_map]
    have he : φ.comp C = algebraMap E K := RingHom.ext (fun a => by simp [φ])
    rw [he]
  rw [law,map_eval₂Hom,hm,over,← eval₂_eq_eval_map]
  have he : (φ ∘ (fun a : Exponents μ d => (X (Sum.inl a) :
      MvPolynomial (Observation μ d) E))) = V ∘ Sum.inl := by
    funext a
    simp [φ]
  unfold φ at he
  simp only [extRows_map,he]
  rfl

omit [Fintype μ] [DecidableEq μ] in
theorem eval_after_map (g : Test σ (MvPolynomial μ K)) (u : σ → MvPolynomial μ K)
    (x : μ → K) :
    eval x (eval u g) = eval (fun i => eval x (u i)) (MvPolynomial.map (eval x) g) := by
  rw [← eval₂_eq_eval_map]
  simpa using (map_eval₂Hom (RingHom.id _) u (eval x) g)

omit [Fintype μ] [DecidableEq μ] in
theorem tangent_of_constant [Infinite K] (g : Test σ (MvPolynomial μ K))
    (v : σ → MvPolynomial μ K)
    (h : ∀ u : σ → K, ∀ c : K, eval ((C ∘ u) + (C c : MvPolynomial μ K) • v) g = eval (C ∘ u) g) :
    tangent g v = 0 := by
  have hs (x : μ → K) : MvPolynomial.map (eval x) (tangent g v) = 0 := by
    rw [map_tangent]
    apply line_zero
    intro u c
    have he := congrArg (eval x) (h u c)
    simp only [eval_after_map,Function.comp_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,map_add,map_mul,eval_C] at he
    exact he
  apply MvPolynomial.ext
  intro a
  apply MvPolynomial.funext
  intro x
  rw [← coeff_map,hs,coeff_zero,coeff_zero,map_zero]

end WSlope.High

end

/-!
# The third group eliminates all high positions

Membership of the exterior coefficient laws in the generated algebra
suffices. The assumptions are ordinary response injectivity at the
origin and the inclusion of the explicitly projected polynomials. No
rank conditions after a nonzero displacement are required.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Hasse

variable {s d : Nat} {μ σ ι E K : Type} [Fintype μ] [DecidableEq μ]
    [Field E] [Field K] [Algebra E K]

abbrev Family (s d : Nat) (μ ι E : Type) [Field E] :=
  Block s μ → Finset μ → ι → Test (Local s d) (MvPolynomial μ E)

def Regular (g : Family s d μ ι E) : Prop :=
  ∀ (e : Block s μ) (T : Finset μ), (∀ j, e j ∈ T) →
    Good (Known s d) (mapTests (eval (0 : μ → E)) (g e T))

def Includes (S : Set (MvPolynomial (Observation μ d) E)) (g : Family s d μ ι E) : Prop :=
  ∀ (e : Block s μ) (T : Finset μ), (∀ j, e j ∈ T) →
    ∀ i m, coeff m (law e T (g e T i)) ∈ Algebra.adjoin E S

omit [Fintype μ] [DecidableEq μ] in
theorem good_over [Fintype σ] [DecidableEq σ] {known : σ → Prop}
    {g : ι → Test σ (MvPolynomial μ E)}
    (h : Good known (mapTests (eval (0 : μ → E)) g)) :
    Good known (fun i => over K (g i)) := by
  classical
  apply good_specializes (eval (0 : μ → K))
  have he : (eval (0 : μ → K)).comp (MvPolynomial.map (algebraMap E K)) =
      (algebraMap E K).comp (eval (0 : μ → E)) := by
    ext <;> simp
  have ht : mapTests (eval (0 : μ → K)) (fun i => over K (g i)) =
      mapTests (algebraMap E K) (mapTests (eval (0 : μ → E)) g) := by
    funext i
    rw [mapTests,over,map_map,he,mapTests,mapTests,map_map]
  rw [ht]
  obtain ⟨row,expo,hu⟩ := exists_minor known _ h
  apply matrix_good known row expo
  rw [← map_system_det]
  exact hu.map _

variable {S : Set (MvPolynomial (Observation μ d) E)}
    {hc : Closed S} {hg : Graded S} {V : Observation μ d → K}
    {g : Family s d μ ι E}

theorem preserves (hi : Includes S g) (hv : V ∈ space K hc hg)
    (e : Block s μ) (T : Finset μ) (he : ∀ j, e j ∈ T)
    (i : ι) (U : Observation μ d → K) :
    eval (externalRows e T ((U+V) ∘ Sum.inl)) (over K (g e T i)) =
    eval (externalRows e T (U ∘ Sum.inl)) (over K (g e T i)) := by
  rw [← law_at,← law_at]
  apply MvPolynomial.ext
  intro a
  rw [coeff_map,coeff_map]
  exact (AlgHom.eqOn_adjoin_iff.mpr ((stabilizes hc hg V).mp hv U)) (hi e T he i a)

variable [Infinite K]

theorem annihilates (hi : Includes S g) (hv : V ∈ space K hc hg)
    (e : Block s μ) (T : Finset μ) (he : ∀ j, e j ∈ T) (i : ι) :
    tangent (over K (g e T i)) (externalRows e T (V ∘ Sum.inl)) = 0 := by
  apply tangent_of_constant
  intro u c
  have hp := preserves hi ((space K hc hg).smul_mem c hv) e T he i (supportLift e u)
  have h1 : externalRows e T (supportLift e u ∘ Sum.inl) = C ∘ u :=
    funext (extRows_lift _ _ _)
  have h2 : externalRows e T ((supportLift e u + c • V) ∘ Sum.inl) =
      (C ∘ u) + (C c : MvPolynomial μ K) • externalRows e T (V ∘ Sum.inl) := by
    change externalRows e T ((supportLift e u ∘ Sum.inl) + c • (V ∘ Sum.inl)) = _
    funext a
    rw [extRows_shift,h1]
    rfl
  rwa [h2,h1] at hp

theorem detects (hr : Regular g) (hi : Includes S g) (hv : V ∈ space K hc hg) :
    DetectsRows s (V ∘ Sum.inl) := by
  intro e T he hp
  exact funext (good_over (K := K) (hr e T he) _ hp (annihilates hi hv e T he))

end WSlope.High

end

/-!
# High-position conditions for a window or retained subfamily

The third group is a concrete set of coefficient polynomials. Its
inclusion in either the retained tests or their generated algebra
implies the pivot bound on the common slot order. For an actual window
one can use integral lifts of bounded degree directly.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss Weighted.Hasse Weighted.Pivot
  WeightedCube.Carrier.Slot Module

variable {s d : Nat} {μ ι E : Type} [Fintype μ] [DecidableEq μ] [Field E]

def Third (g : Family s d μ ι E) : Set (MvPolynomial (Observation μ d) E) :=
  {p | ∃ (e : Block s μ) (T : Finset μ), (∀ j, e j ∈ T) ∧
    ∃ i m, p = coeff m (law e T (g e T i))}

theorem includes_iff {g : Family s d μ ι E} {S : Set (MvPolynomial (Observation μ d) E)} :
    Includes S g ↔ Third g ⊆ Algebra.adjoin E S := by
  constructor
  · rintro h _ ⟨e,T,he,i,m,rfl⟩
    exact h e T he i m
  · intro h e T he i m
    exact h ⟨e,T,he,i,m,rfl⟩

theorem includes_of_subset {g : Family s d μ ι E}
    {S : Set (MvPolynomial (Observation μ d) E)} (h : Third g ⊆ S) : Includes S g :=
  includes_iff.mpr (h.trans Algebra.subset_adjoin)

variable {Ω H : Type} [LinearOrder Ω] [Field H] [Infinite H] [Algebra E H]
    {A : Finset Ω} [LinearOrder (Entry (n := d) A)]
    {S : Set (MvPolynomial (Entry (n := d) A) E)} {g : Family s d A ι E}

omit [LinearOrder (Entry (n := d) A)] in
theorem retained_determined (hs : 0 < s)
    (hc : Closed S) (hg : Graded S) (hr : Regular g) (hi : Includes S g) :
    ∀ V ∈ space H hc hg, (∀ i ∈ lower A d s, V i = 0) → V = 0 :=
  determined hs (fun _ hv => detects hr hi hv)

variable {K Γ k U V J : Type} [Field K] [Field k] [Algebra k E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ} {B : ℕ}
    [Fintype J] [DecidableEq J] {b : Basis J K (restrictTotalDegree (Entry (n := d) A) K B)}
    {Y : Entry (n := d) A → MvPolynomial U K}
    {Z : Entry (n := d) A → MvPolynomial V K} {a : K} {w : Window u b Y a}

def Lifted (r : Data u k) (Z : Entry (n := d) A → MvPolynomial V K)
    (y : V → E) (a : K) (B : ℕ) (g : Family s d A ι E) : Prop :=
  ∀ f ∈ Third g, ∃ p : (r.test (noisy Z a)).integer, p.val.totalDegree ≤ B ∧
    slice (algebraMap k E) y (r.residue (noisy Z a) p) = f

omit [LinearOrder (Entry (n := d) A)] in
theorem window_includes (m : w.Match Z) (r : Data u k) (y : V → E)
    (h : Lifted r Z y a B g) :
    Includes (Set.range (m.polys r y)) g := by
  apply includes_iff.mpr
  intro f hf
  obtain ⟨p,hp,rfl⟩ := h f hf
  exact m.in_adjoin r y p hp

omit [LinearOrder (Entry (n := d) A)] in
theorem window_determined (m : w.Match Z) (r : Data u k) (y : V → E)
    (hs : 0 < s) (hr : Regular g) (h : Lifted r Z y a B g) :
    ∀ U ∈ m.plane r y H, (∀ i ∈ lower A d s, U i = 0) → U = 0 :=
  retained_determined hs (m.rows r y).closed (m.rows r y).graded
    hr (window_includes m r y h)

end WSlope.High

end

/-!
# Scalar lifts and their degree

The universal test on a local coefficient block is evaluated after
substituting the displacement projection. Each resulting coefficient
in the exterior parameters has total degree at most the original test
degree in all observed rows.
-/

noncomputable section
namespace WSlope.High

open Global Param MvPolynomial
open scoped Classical

variable {s d : Nat} {μ K : Type} [Fintype μ] [DecidableEq μ] [Field K]

def raw (e : Block s μ) (T : Finset μ) :
    Test (Local s d) K →+* Nested (Observation μ d) μ K :=
  eval₂Hom (C.comp C) (externalRows e T (fun i => X (Sum.inl i)))

theorem projected_degree (e : Block s μ) (T : Finset μ) (a : Local s d) :
    Bounded (externalRows e T
      (fun i => X (Sum.inl i) : Exponents μ d → MvPolynomial (Observation μ d) K) a) 1 := by
  intro m
  by_cases hm : m ∈ Set.range (box μ d)
  · obtain ⟨v,rfl⟩ := hm
    rw [externalRows,pack_coeff]
    split <;> simp
  · rw [externalRows,pack_other _ _ _ hm,totalDegree_zero]
    exact Nat.zero_le _

theorem raw_degree (e : Block s μ) (T : Finset μ) (p : Test (Local s d) K) :
    Bounded (raw e T p) p.totalDegree := by
  unfold raw
  conv => lhs; arg 2; rw [p.as_sum]
  rw [map_sum]
  apply bound_sum
  intro m hm
  rw [eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod]
  have hc := boundC (σ := μ) (le_of_eq (totalDegree_C (σ := Observation μ d) (coeff m p)))
  have hp := bound_prod m.support
    (fun a => (externalRows e T
      (fun i => X (Sum.inl i) : Exponents μ d → MvPolynomial (Observation μ d) K) a)^m a)
    (fun a => m a * 1) (fun a => (projected_degree e T a).pow _)
  apply (hc.mul hp).mono
  simp only [zero_add,mul_one]
  exact le_totalDegree hm

end WSlope.High

end

/-!
# Substituting projected noise into a joint displacement expansion

The first group of indeterminates records a chart. External parameters
are the outer polynomial variables. Pulling back substitutes the actual
projected noise for independent local noise, and commutes with every
coefficient map, including the valuation inclusion and reduction.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial

variable {s d : Nat} {μ K R V : Type} [Fintype μ] [DecidableEq μ]
    [CommRing K] [CommRing R]

abbrev Expansion (μ V I R : Type) [CommRing R] := MvPolynomial μ (MvPolynomial (V ⊕ I) R)

def pullIn (e : Block s μ) (T : Finset μ) :
    MvPolynomial (V ⊕ Local s d) R →+* Expansion μ V (Observation μ d) R :=
  eval₂Hom (C.comp C) (Sum.elim (fun j => C (X (.inl j)))
    (externalRows e T (fun a => X (.inr (.inl a)))))

def pull (e : Block s μ) (T : Finset μ) :
    Expansion μ V (Local s d) R →+* Expansion μ V (Observation μ d) R :=
  eval₂Hom (pullIn e T) X

@[simp] theorem pull_C (e : Block s μ) (T : Finset μ) (p : MvPolynomial (V ⊕ Local s d) R) :
    pull e T (C p) = pullIn e T p := eval₂Hom_C _ _ _

@[simp] theorem pull_X (e : Block s μ) (T : Finset μ) (i : μ) :
    pull e T (X i : Expansion μ V (Local s d) R) = X i := eval₂Hom_X' _ _ _

theorem map_pullIn (e : Block s μ) (T : Finset μ) (φ : R →+* K)
    (p : MvPolynomial (V ⊕ Local s d) R) :
    MvPolynomial.map (MvPolynomial.map φ) (pullIn e T p) =
      pullIn e T (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pullIn]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ a hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,map_X]
    cases a with
    | inl j => simp [pullIn]
    | inr i =>
      have he : (MvPolynomial.map φ ∘ (fun a : Exponents μ d =>
          (X (.inr (.inl a)) : MvPolynomial (V ⊕ Observation μ d) R))) =
          fun a => X (.inr (.inl a)) := by funext a; simp
      simp only [pullIn,eval₂Hom_X',Sum.elim_inr,extRows_map,he]

theorem map_pull (e : Block s μ) (T : Finset μ) (φ : R →+* K)
    (p : Expansion μ V (Local s d) R) :
    MvPolynomial.map (MvPolynomial.map φ) (pull e T p) =
      pull e T (MvPolynomial.map (MvPolynomial.map φ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [pull_C,map_pullIn,map_C,pull_C]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ a hf => rw [map_mul,map_mul,hf,map_mul,map_mul,pull_X,map_X,map_X,pull_X]

end WSlope.High

end

/-!
# The commuting square over the valued field

In the first route one forms a local test on the displaced chart and
adds independent local noise. In the second one evaluates the projected
scalar test on the full noisy tuple. Pulling back the local errors
to projected errors identifies the two routes exactly.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss

variable {s d : Nat} {μ K V : Type} [Fintype μ] [DecidableEq μ] [Field K]

abbrev chartIn (I : Type) (K : Type) [Field K] (V : Type) :
    MvPolynomial V K →+* MvPolynomial (V ⊕ I) K :=
  (rename Sum.inl).toRingHom

theorem pullIn_chart (e : Block s μ) (T : Finset μ) (p : MvPolynomial V K) :
    pullIn (d := d) e T (chartIn (Local s d) K V p) =
      C (chartIn (Observation μ d) K V p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pullIn,chartIn]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ a hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul]
    simp [pullIn,chartIn]

theorem pull_chart (e : Block s μ) (T : Finset μ) (p : MvPolynomial μ (MvPolynomial V K)) :
    pull (d := d) e T (MvPolynomial.map (chartIn (Local s d) K V) p) =
      MvPolynomial.map (chartIn (Observation μ d) K V) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C,pull_C,pullIn_chart,map_C]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ a hf => rw [map_mul,map_mul,hf,map_mul,map_X,map_X,pull_X]

def face (e : Block s μ) (T : Finset μ) (Z : Observation μ d → MvPolynomial V K) (a : K) :
    Test (Local s d) K →+* Expansion μ V (Local s d) K :=
  eval₂Hom (C.comp C) fun i =>
    MvPolynomial.map (chartIn (Local s d) K V) (externalRows e T (Z ∘ Sum.inl) i)
      + C (C a * X (.inr i))

theorem pull_face_X (e : Block s μ) (T : Finset μ) (Z : Observation μ d → MvPolynomial V K)
    (a : K) (j : Local s d) :
    pull e T (face e T Z a (X j)) = externalRows e T (noisy Z a ∘ Sum.inl) j := by
  have he : noisy Z a ∘ Sum.inl =
      (chartIn (Observation μ d) K V ∘ (Z ∘ Sum.inl)) +
       (C a : MvPolynomial (V ⊕ Observation μ d) K) • (fun i => X (.inr (.inl i))) := by
    funext i
    rfl
  rw [he,extRows_shift,face,eval₂Hom_X',map_add,pull_chart,extRows_map,pull_C,map_mul]
  simp [pullIn,eval₂Hom_X']

theorem pull_face (e : Block s μ) (T : Finset μ) (Z : Observation μ d → MvPolynomial V K)
    (a : K) (p : Test (Local s d) K) :
    pull e T (face e T Z a p) =
      MvPolynomial.map (aeval (noisy Z a)).toRingHom (raw e T p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [face,pullIn,raw]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ j hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,pull_face_X,raw,eval₂Hom_X',extRows_map]
    have he : ((aeval (noisy Z a)).toRingHom ∘
        (fun i : Exponents μ d => (X (.inl i) : MvPolynomial (Observation μ d) K))) =
        noisy Z a ∘ Sum.inl := by
      funext i
      simp
    rw [he]

end WSlope.High

end

/-!
# Pullback commutes with reduction and fixing the chart

The retained law is the polynomial at the local noisy point, with
the chart coordinates fixed after reduction, followed by the actual
substitution of projected errors.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss

variable {s d : Nat} {μ σ E V R : Type} [Fintype μ] [DecidableEq μ] [Field E] [CommRing R]

def turn : MvPolynomial μ (MvPolynomial σ E) →+* MvPolynomial σ (MvPolynomial μ E) :=
  eval₂Hom (MvPolynomial.map C) (fun i => C (X i))

theorem slice_pullIn (e : Block s μ) (T : Finset μ) (φ : R →+* E) (y : V → E)
    (p : MvPolynomial (V ⊕ Local s d) R) :
    MvPolynomial.map (slice φ y) (pullIn e T p) =
      law e T (MvPolynomial.map C (slice φ y p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [law,pullIn]
  | add _ _ hf hg =>
    rw [map_add,map_add,hf,hg,map_add,map_add]
    simp [law]
  | mul_X _ j hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul]
    cases j with
    | inl j => simp [pullIn,law]
    | inr i =>
      have he : (slice φ y ∘ (fun i : Exponents μ d =>
          (X (.inr (.inl i)) : MvPolynomial (V ⊕ Observation μ d) R))) =
          fun i => X (.inl i) := by funext a; simp
      simp only [pullIn,eval₂Hom_X',Sum.elim_inr,extRows_map,he,slice_right,map_X,
        law,map_mul]

theorem slice_pull (e : Block s μ) (T : Finset μ) (φ : R →+* E) (y : V → E)
    (p : Expansion μ V (Local s d) R) :
    MvPolynomial.map (slice φ y) (pull e T p) =
      law e T (turn (MvPolynomial.map (slice φ y) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [pull_C,slice_pullIn,map_C,turn,eval₂Hom_C]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]; simp [law]
  | mul_X _ j hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,pull_X,map_X,map_X]
    simp [law,turn]

omit [Fintype μ] [DecidableEq μ] in
theorem turn_zero (p : MvPolynomial μ (MvPolynomial σ E)) :
    MvPolynomial.map (eval (0 : μ → E)) (turn p) = eval 0 p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [turn,eval₂Hom_C,map_map,eval_C]
    have he : (eval (0 : μ → E)).comp C = RingHom.id E := by ext a; simp
    rw [he,map_id]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul]
    simp [turn]

end WSlope.High

end
