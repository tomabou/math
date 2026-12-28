import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.AdjoinRoot
import WeightedEdmonds.Local.Shifts

/-!
# Lifts after extension of the center field

The parametrization, its universal equations, and the low layers of
a polynomial commute with the scalar embedding. In the extended proof,
the same local equations still apply to the actual determinant.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial

variable {P s d ℓ m N : Nat} {μ K F L : Type} [Field K] [Field F] [Field L]

theorem vanishes_extension (φ : K →+* F)
    (f : Index ℓ (Local s d) → Test (Local s d) K)
    (h : Vanishes (model s d K) f) :
    Vanishes (model s d F) (mapTests φ f) := by
  let ψ := (C (σ := Coord s d)).comp φ
  have he : MvPolynomial.eval₂Hom ψ X ∘ model s d K = model s d F :=
    funext fun a => model_at ψ X a
  intro a
  have hz := h.specialize ψ X a
  rw [he] at hz
  change MvPolynomial.eval₂ C (model s d F) (MvPolynomial.map φ (f a)) = 0
  rw [MvPolynomial.eval₂_map]
  exact hz

theorem map_layer (φ : K →+* F) (p : MvPolynomial μ (Polynomial K)) (k : Nat) :
    MvPolynomial.map φ (layer p k) =
      layer (MvPolynomial.map (Polynomial.mapRingHom φ) p) k := by
  apply MvPolynomial.ext
  intro v
  rw [MvPolynomial.coeff_map,layer_coeff,layer_coeff,MvPolynomial.coeff_map]
  exact (Polynomial.coeff_map φ _).symm

theorem map_layers [Fintype μ] [DecidableEq μ] (φ : K →+* F)
    (p : MvPolynomial μ (Polynomial K)) (P d : Nat) :
    mapFull φ (coefficients d 0 (layers P p)) =
      coefficients d 0 (layers P (MvPolynomial.map (Polynomial.mapRingHom φ) p)) := by
  funext b u
  unfold mapFull coefficients layers
  rw [← MvPolynomial.coeff_map,WeightedCube.map_shift,map_layer]
  simp

theorem map_representation (φ : K →+* F) (ψ : Polynomial F →+* L)
    (hψ : Function.Injective ψ)
    {p : MvPolynomial (Fin m) (Polynomial K)}
    {M : WScaling.Polynomial.Square N L}
    {A : Fin m → WScaling.Polynomial.Square N L} {c : L}
    (h : Represents (ψ.comp (Polynomial.mapRingHom φ)) p M A c d) :
    Represents ψ (MvPolynomial.map (Polynomial.mapRingHom φ) p) M A c d := by
  refine ⟨hψ,h.rank,?_⟩
  rw [← h.identity]
  apply MvPolynomial.ext
  intro v
  simp only [MvPolynomial.coeff_map,RingHom.comp_apply]

end WSlope.Param

end

/-!
# A valid state has a bounded-degree certificate over its own field

The field of the symbolic center and the independent Laurent time
variable enter the proof in two distinct steps. The final certificate
is a polynomial in the center variables over K.
-/

noncomputable section

namespace WSlope.Param

open Global MvPolynomial WScaling WScaling.Polynomial WScaling.Interface

variable {m N d s ℓ : Nat} {K : Type} [Field K]
variable {u : Weight m} {v : State m K}

theorem current_budget (M : Square N K) (A : Fin m → Square N K)
    (ha : ∀ i, (A i).rank ≤ d) (hv : Valid (terms (pencil M A).det) u v)
    {f : Index ℓ (Local s d) → Test (Local s d) K}
    (hf : Vanishes (model s d K) f) (hs : SparseFamily f ℓ) (hℓ : ℓ ≤ 2 ^ s) (P : Nat) :
    Budget (fun θ => s < Fintype.card (Fin m) →
      Certified (canonical P f)
        (coefficients d θ (current (pencil M A).det u v.mu P)))
      (chartCost m (Raw.boxTests f)) := by
  let F := Extension K
  let φ := embed K
  let ψ := algebraMap (_root_.Polynomial F) (Extension F)
  letI : Infinite F := extension_infinite K
  letI : Infinite (Extension F) := extension_infinite F
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hinj : Function.Injective (ψ.comp (_root_.Polynomial.mapRingHom φ)) :=
    hψ.comp (_root_.Polynomial.map_injective φ φ.injective)
  obtain ⟨_,_,_,h⟩ := represented_lift _ hinj M A ha hv
  have hr := map_representation φ ψ hψ h
  let B := current (pencil M A).det u v.mu P
  have hl : ExactLifts (mapFull φ (coefficients d 0 B)) (mapTests φ f) := by
    unfold B
    rw [← lifted_layers hv P, map_layers]
    exact hr.lifts P (vanishes_extension φ f hf)
  have hb := chart_over_base φ _ _ hs hℓ hl
  conv at hb => rhs; rw [Fintype.card_fin]
  apply hb.mono
  intro θ hθ ht
  have hw := hθ ht
  rw [moved_coefficients _ _ _ (current_degree (pencil_degree M A ha) _ _ _), add_zero] at hw
  exact hw

end WSlope.Param

end

/-!
# The bidegree of the expanded local equations

Translation acts linearly on the table entries, and with degree at most
sd in the displacement variables. The bounds here are uniform in the
field and the equation coefficients.
-/

noncomputable section

namespace WSlope.Param

open Global Raw MvPolynomial

variable {μ K σ : Type} [Field K] {s d a : Nat}

theorem bound_scalar_map (p : MvPolynomial μ K) :
    Bounded (MvPolynomial.map C p : Nested σ μ K) 0 := by
  intro m
  rw [MvPolynomial.coeff_map, totalDegree_C]

theorem box_shift_entry (i j : Local s d) :
    shiftEntry (box (Fin s) d) X i j =
      (MvPolynomial.map C (shiftEntry (box (Fin s) d) X i j :
        MvPolynomial (Fin s) K) : Nested σ (Fin s) K) := by
  have he : MvPolynomial.map C ∘ (X : Fin s → MvPolynomial (Fin s) K) =
      (X : Fin s → Nested σ (Fin s) K) := by funext a; simp
  rw [map_shiftEntry, he]

def transInput (i : Local s d) : Nested (Local s d) (Fin s) K :=
  translateVec (box (Fin s) d) X (C ∘ X) i

theorem transInput_inner (i : Local s d) :
    Bounded (transInput i : Nested (Local s d) (Fin s) K) 1 := by
  unfold transInput translateVec transformVec
  apply bound_sum
  intro j _
  rw [box_shift_entry,Function.comp_apply]
  exact (bound_scalar_map _).mul (boundC (totalDegree_X j).le)

theorem symbolic_inner (f : Test (Local s d) K)
    (h : ∀ m ∈ f.support, mass m ≤ a) :
    Bounded (symbolic (box (Fin s) d) f) a := by
  unfold symbolic
  rw [f.as_sum,map_sum]
  apply bound_sum
  intro m hm
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  have hc := boundC (σ := Fin s) (le_of_eq
    (totalDegree_C (σ := Local s d) (coeff m f)))
  have hp := bound_prod Finset.univ (fun x => (transInput (K := K) x)^m x)
    (fun x => m x * 1) (fun x => (transInput_inner x).pow _)
  apply (hc.mul hp).mono
  simp only [zero_add, mul_one]
  exact h m hm

end WSlope.Param

end

/-!
# A uniform bound on the local row count and test degree

There is one raw equation per ordered choice of ℓ coordinates. Its
expansion has degree at most ℓ in the table and ℓsd in displacement.
This gives bounds even for the canonical support cover used in the code.
-/

noncomputable section

namespace WSlope.Param

open Global Raw MvPolynomial

variable {μ σ ι K : Type} [Field K] {s d ℓ : Nat}

def LowDegree (f : ι → Test σ K) [Fintype σ] (ℓ : Nat) : Prop :=
  ∀ i, ∀ m ∈ (f i).support, mass m ≤ ℓ

theorem selected_degree [Fintype σ] (p : Test σ K) (t : Index ℓ σ)
    (hi : ∀ i, degreeOf i p ≤ 1) (hz : ∀ i ∉ Set.range t, degreeOf i p = 0) :
    ∀ m ∈ p.support, mass m ≤ ℓ := by
  classical
  intro m hm
  let S := Finset.univ.map t
  have he : ∀ i ∈ Finset.univ, i ∉ S → m i = 0 := by
    intro i _ hn
    have hn' : i ∉ Set.range t := by
      rintro ⟨j,rfl⟩
      exact hn (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf i hm).trans (hz i hn').le)
  rw [mass,← Finset.sum_subset (Finset.subset_univ S) he]
  calc
    _ ≤ ∑ _ ∈ S, 1 :=
      Finset.sum_le_sum fun i _ => (monomial_le_degreeOf i hm).trans (hi i)
    _ = ℓ := by simp [S]

end WSlope.Param

end

/-!
# The full signed sparse trial

The original objective w is reported. A second objective v may be
supplied as a compression preserving signs on bounded differences.
Setting v=w needs no promise. All coefficients and all auxiliary
choices are over the specified finite grid or its working field.
-/

noncomputable section

namespace WSlope.Param

open Global WScaling WScaling.Polynomial WScaling.Interface
open scoped Classical NNRat

abbrev Equations (s ℓ d : Nat) (K : Type) [Field K] :=
  Index ℓ (Local s (max 1 d)) → Test (Local s (max 1 d)) K

end WSlope.Param

end

section
/-!
# Smaller arities in ranks one and two

A single term of the binomial theorem bounds the number of parameter
monomials. The resulting numerical tests use only small exponents.
-/

namespace WSlope.Param

private theorem choose_geometric {u a p n : Nat} (hn : n ≤ 2^u * a)
    (hp : p ≤ n) (hh : (1+2^u)^(2^u) ≤ 4 * (2^u)^(2^u)) :
    n.choose p ≤ 2^(2*a+u*p) := by
  let q := 2^u
  let m := q*a
  have hpm : p ≤ m := hp.trans hn
  have hq : 0 < q := Nat.pow_pos (by decide)
  have ha : q^(m-p) * m.choose p ≤ (1+q)^m := by
    rw [add_pow]
    have he := Finset.single_le_sum (s := Finset.range (m+1))
      (f := fun i => (1:Nat)^i * q^(m-i) * m.choose i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hpm))
    simpa only [one_pow,one_mul] using he
  have hb : (1+q)^m ≤ 4^a * q^m := by
    unfold m
    rw [Nat.pow_mul,Nat.pow_mul q,← Nat.mul_pow]
    exact Nat.pow_le_pow_left hh a
  apply (Nat.choose_le_choose p hn).trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := m-p) hq)
  apply (ha.trans hb).trans
  rw [Nat.pow_add,Nat.pow_mul 2 2 a,Nat.pow_mul 2 u p]
  change 4^a * q^m ≤ q^(m-p) * (4^a * q^p)
  rw [Nat.mul_left_comm,← Nat.pow_add,Nat.sub_add_cancel hpm]

set_option exponentiation.threshold 9000 in
theorem rank_one_count : Count 10 1 (2^10) := by
  unfold Count
  rw [← Nat.choose_symm_add]
  apply (choose_geometric (u := 6) (a := 178) (p := 101) (n := 11365) (by decide) (by decide) (by decide)).trans_lt
  exact Nat.pow_lt_pow_right (by decide) (by decide)

set_option exponentiation.threshold 9000 in
theorem rank_two_count : Count 13 2 (2^13) := by
  unfold Count
  rw [← Nat.choose_symm_add]
  apply (choose_geometric (u := 8) (a := 867) (p := 677) (n := 221861) (by decide) (by decide) (by decide)).trans_lt
  exact Nat.pow_lt_pow_right (by decide) (by decide)

end WSlope.Param

end

/-!
# Complementary squarefree products

Give every coordinate a weight equal to its parameter degree. Whenever
the sum of these weights is at most 2L+1, one of each complementary
pair of squarefree products is within degree L. The substitution kernel
on that subspace supplies the required multiaffine relation.
-/

noncomputable section
namespace WSlope.Param.Refined

open Finset MvPolynomial
variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

def light (w : I → Nat) (L : Nat) : Set (I →₀ Nat) :=
  {a | (∀ i, a i ≤ 1) ∧ ∑ i ∈ a.support, w i ≤ L}

omit [Fintype I] in
theorem light_inj (w : I → Nat) (L : Nat) :
    Function.Injective (fun a : light w L => a.val.support) := by
  intro a b h
  change a.val.support = b.val.support at h
  apply Subtype.ext
  ext i
  have hh : a.val i ≠ 0 ↔ b.val i ≠ 0 := by
    rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff,h]
  have ha := a.property.1 i
  have hb := b.property.1 i
  omega

instance lightFinite (w : I → Nat) (L : Nat) : Finite (light w L) :=
  Finite.of_injective _ (light_inj w L)

theorem light_count (w : I → Nat) (L : Nat) (hw : ∑ i, w i ≤ 2*L+1) :
    2^Fintype.card I ≤ 2 * Nat.card (light w L) := by
  classical
  let p : Finset I → Prop := fun s => ∑ i ∈ s, w i ≤ L
  let good := univ.filter p
  let bad := univ.filter (fun s => ¬ p s)
  have hbg : bad.card ≤ good.card := by
    apply card_le_card_of_injOn (fun s => sᶜ)
    · intro s hs
      have ht : ¬p s := (mem_filter.mp hs).2
      unfold p at ht
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change ∑ i ∈ sᶜ, w i ≤ L
      have hh := sum_add_sum_compl s w
      omega
    · intro a _ b _ he
      simpa only [compl_compl] using congrArg (fun s : Finset I => sᶜ) he
  have hc : good.card + bad.card = 2^Fintype.card I := by
    rw [← Fintype.card_finset, ← card_univ]
    exact card_filter_add_card_filter_not p
  let e (s : ↥good) : I →₀ Nat := Finsupp.equivFunOnFinite.symm
    (fun i => if i ∈ s.val then 1 else 0)
  have he (s : ↥good) : (e s).support = s.val := by
    ext i
    by_cases hi : i ∈ s.val <;> simp [e,hi]
  have hm (s : ↥good) : e s ∈ light w L := by
    constructor
    · intro i
      by_cases hi : i ∈ s.val <;> simp [e,hi]
    · rw [he]
      exact (mem_filter.mp s.property).2
  have hl : Nat.card ↥good ≤ Nat.card (light w L) := by
    apply Nat.card_le_card_of_injective (fun s => ⟨e s,hm s⟩)
    intro a b hh
    exact Subtype.ext ((he a).symm.trans ((congrArg (fun s : light w L =>
      s.val.support) hh).trans (he b)))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hl
  omega

theorem light_relation (g : I → MvPolynomial J K) (w : I → Nat) (L : Nat)
    (hw : ∑ i, w i ≤ 2*L+1) (hg : ∀ i, (g i).totalDegree ≤ w i)
    (hc : 2 * (Fintype.card J + L).choose L < 2^Fintype.card I) :
    ∃ f : MvPolynomial I K, (∀ i, degreeOf i f ≤ 1) ∧ f ≠ 0 ∧ aeval g f = 0 := by
  classical
  let T := restrictSupport K (light w L)
  letI := Fintype.ofFinite (light w L)
  letI : Module.Finite K T := Module.Finite.of_basis (basisRestrictSupport K _)
  have hd : (Fintype.card J + L).choose L < Module.finrank K T := by
    unfold T
    rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
    have hh := light_count w L hw
    omega
  have hm (f : MvPolynomial I K) (hf : f ∈ T) : (aeval g f).totalDegree ≤ L := by
    have hs : ↑f.support ⊆ light w L := (mem_restrictSupport_iff K).mp hf
    conv_lhs => arg 1; arg 2; rw [as_sum f]
    rw [map_sum]
    apply (totalDegree_finset_sum _ _).trans
    refine Finset.sup_le_iff.mpr fun a ha => ?_
    rw [aeval_monomial,MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    unfold Finsupp.prod
    apply (Weighted.Count.total_prod a.support _).trans
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hs ha).2
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul ((hs ha).1 i) (hg i)).trans_eq
      (one_mul _))
  obtain ⟨f,hf,ht⟩ := Weighted.Count.ker_subst g L T hm hd
  have hs : ↑f.support ⊆ light w L := (mem_restrictSupport_iff K).mp hf
  exact ⟨f,fun i => degreeOf_le_iff.mpr fun a ha => (hs ha).1 i,ht⟩

private theorem choose_tilt {q a p n : Nat} (hn : n ≤ (q+1)*p)
    (hh : (1+(q+1))^(q+1) ≤ a * (q+1)^q) :
    n.choose p ≤ a^p := by
  let b := q+1
  let m := b*p
  have hpm : p ≤ m := by
    unfold m b
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have ha : b^(m-p) * m.choose p ≤ (1+b)^m := by
    rw [add_pow 1 b m]
    have he := Finset.single_le_sum (s := Finset.range (m+1))
      (f := fun i => (1:Nat)^i * b^(m-i) * m.choose i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hpm))
    simpa only [one_pow,one_mul] using he
  apply (Nat.choose_le_choose p hn).trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := m-p) (Nat.succ_pos q))
  apply ha.trans
  have hm : m-p = q*p := by
    unfold m b
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [hm,Nat.pow_mul (q+1) q p]
  unfold m b
  rw [Nat.pow_mul, Nat.mul_comm, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left hh p

def Reduced (s d : Nat) :=
  let p := 1+(s*d)*(s*d)
  let L := ((s*d+2)*(2^s))/4
  2 * (p+L).choose L < 2^(2^s)

theorem reduced_suffices (s d q a : Nat)
    (hn : 1+(s*d)*(s*d) + ((s*d+2)*(2^s))/4 ≤ (q+1)*(1+(s*d)*(s*d)))
    (hh : (1+(q+1))^(q+1) ≤ a * (q+1)^q)
    (he : 2 * a^(1+(s*d)*(s*d)) < 2^(2^s)) : Reduced s d := by
  unfold Reduced
  dsimp only
  rw [← Nat.choose_symm_add]
  exact (Nat.mul_le_mul_left 2 (choose_tilt hn hh)).trans_lt he

set_option exponentiation.threshold 9000 in
theorem rank_one_count : Reduced 9 1 :=
  reduced_suffices 9 1 18 57 (by decide) (by decide) (by decide)

set_option exponentiation.threshold 9000 in
theorem rank_two_count : Reduced 12 2 :=
  reduced_suffices 12 2 47 132 (by decide) (by decide) (by decide)

end WSlope.Param.Refined

end

section
/-!
# A block size logarithmic in the rank bound

For d ≤ 2ᵗ take s = 3t+12. The total number of available positions
is then (d+1)^s and the number 2^s of positions per relation is at
most a constant times the cube of the adjusted rank bound when t is minimal.
-/

namespace WSlope.Param

def logSize (t : Nat) := 3*t+12

private theorem log_factor (t : Nat) :
    2 * logSize t * (1 + logSize t * logSize t) < 2^(t+12) := by
  induction t with
  | zero => decide
  | succ t ih =>
      rw [show t.succ + 12 = t+12+1 by omega,Nat.pow_succ]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide))
      unfold logSize
      ring_nf
      omega

private theorem size_factor (t : Nat) : 4*logSize t ≤ 2^(2*t+12) := by
  induction t with
  | zero => decide
  | succ t ih =>
      rw [show 2*t.succ+12 = 2*t+12+2 by omega,Nat.pow_add]
      unfold logSize at *
      omega

private theorem rank_factor {t d : Nat} (hd : d ≤ 2^t) :
    4*(logSize t*d) ≤ 2^logSize t := by
  conv_rhs => rw [show logSize t = 2*t+12+t from by unfold logSize; omega, Nat.pow_add]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (size_factor t) hd

private theorem small_total {s r : Nat} (hb : 4 ≤ 2^s) (hr : 4*r ≤ 2^s) :
    (1+r*r)+(1+r)*2^s ≤ 2^(2*s) := by
  let b := 2^s
  have hB : 4 ≤ b := hb
  have hs : 4*r ≤ b := hr
  have ha : 16*(r*r) ≤ b*b := by
    rw [show 16*(r*r) = 4*r*(4*r) by ring]
    exact Nat.mul_le_mul hs hs
  have he : 16 ≤ b*b := Nat.mul_le_mul hB hB
  have hc : 2*((1+r)*b) ≤ b*b := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm 2 s,Nat.pow_mul,pow_two]
  change (1+r*r)+(1+r)*b ≤ b*b
  omega

theorem logarithmic_count {d t : Nat} (hd : d ≤ 2^t) :
    Count (logSize t) d (2^(logSize t)) := by
  let s := logSize t
  let p := 1+(s*d)*(s*d)
  let n := p+(1+s*d)*2^s
  have hB : 4 ≤ 2^s :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ s by unfold s logSize; omega)
  have hn : n ≤ 2^(2*s) := small_total hB (rank_factor hd)
  have hp : p ≤ (1+s*s) * 2^(2*t) := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm 2 t,Nat.pow_mul,pow_two]
    apply Nat.add_le_add (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    rw [show s*s*(2^t*2^t) = (s*2^t)*(s*2^t) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ hd)
  have hex : 2*s*p < 2^s := by
    calc
      _ ≤ 2*s*((1+s*s)*2^(2*t)) := Nat.mul_le_mul_left _ hp
      _ = 2*s*(1+s*s)*2^(2*t) := (Nat.mul_assoc _ _ _).symm
      _ < 2^(t+12)*2^(2*t) :=
        Nat.mul_lt_mul_of_pos_right (log_factor t) (Nat.pow_pos (by decide))
      _ = 2^s := by rw [← Nat.pow_add]; congr 1; unfold s logSize; omega
  have hc : n.choose p ≤ n^p := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
  unfold Count
  rw [← Nat.choose_symm_add]
  apply hc.trans_lt
  apply (Nat.pow_le_pow_left hn p).trans_lt
  rw [← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) hex

end WSlope.Param

end

/-!
# Degree tracking with a signed slope

For nested parameter and displacement polynomials record an affine bound
on the parameter degree of each nonzero displacement coefficient. The
slope can be negative. The bound is stable under products and determinants.
-/

noncomputable section
namespace WSlope.Param.Refined
open MvPolynomial
variable {σ τ ι K : Type} [Field K] {a b e : ℤ}

def size (m : σ →₀ Nat) := m.sum (fun _ => id)

def AtMost (p : MvPolynomial τ K) (e : ℤ) := p ≠ 0 → (p.totalDegree : ℤ) ≤ e

theorem AtMost.add {p q : MvPolynomial τ K} (hp : AtMost p e)
    (hq : AtMost q e) : AtMost (p+q) e := by
  by_cases h : p = 0
  · rw [h,zero_add]; exact hq
  by_cases g : q = 0
  · rw [g,add_zero]; exact hp
  intro _
  specialize hp h
  specialize hq g
  have hh := totalDegree_add p q
  omega

theorem AtMost.sum (s : Finset ι) (f : ι → MvPolynomial τ K)
    (h : ∀ i ∈ s, AtMost (f i) e) : AtMost (∑ i ∈ s, f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AtMost]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem AtMost.mul {p q : MvPolynomial τ K} (hp : AtMost p a)
    (hq : AtMost q b) : AtMost (p*q) (a+b) := by
  intro h
  specialize hp (left_ne_zero_of_mul h)
  specialize hq (right_ne_zero_of_mul h)
  have hm := totalDegree_mul p q
  omega

def Cone (p : Nested τ σ K) (a b : ℤ) := ∀ m, AtMost (coeff m p) (a+b*size m)

theorem Cone.add {p q : Nested τ σ K} (hp : Cone p a e) (hq : Cone q a e) :
    Cone (p+q) a e := by
  intro m
  rw [coeff_add]
  exact (hp m).add (hq m)

theorem Cone.mul {p q : Nested τ σ K} (hp : Cone p a e) (hq : Cone q b e) :
    Cone (p*q) (a+b) e := by
  classical
  intro m
  rw [coeff_mul]
  apply AtMost.sum
  intro n hn
  have he : size m = size n.1 + size n.2 := by
    rw [← Finset.mem_antidiagonal.mp hn]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  rw [he,Nat.cast_add,mul_add,add_add_add_comm]
  exact (hp n.1).mul (hq n.2)

theorem cone_C {p : MvPolynomial τ K} (h : (p.totalDegree : ℤ) ≤ a) :
    Cone (C p : Nested τ σ K) a e := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m
    simpa [size,AtMost] using (fun _ : p ≠ 0 => h)
  · simp [AtMost]

theorem cone_X (i : σ) (e : ℤ) : Cone (X i : Nested τ σ K) (-e) e := by
  classical
  intro m
  rw [coeff_X']
  split
  · subst m
    have hs : size (Finsupp.single i 1) = 1 :=
      Finsupp.sum_single_index (by rfl)
    simp [hs,AtMost]
  · simp [AtMost]

theorem cone_int (z : ℤ) (e : ℤ) : Cone (z : Nested τ σ K) 0 e := by
  have h : C (C (z : K)) = (z : Nested τ σ K) := by simp
  rw [← h]
  exact cone_C (by rw [totalDegree_C]; exact le_rfl)

theorem cone_product (s : Finset ι) (f : ι → Nested τ σ K) (h : ∀ i, Cone (f i) a e) :
    Cone (∏ i ∈ s, f i) (s.card*a) e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (cone_int (τ := τ) (σ := σ) (K := K) 1 e)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul,one_mul,mul_comm (f i)]
    exact ih.mul (h i)

theorem cone_det [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Nested τ σ K))
    (h : ∀ i j, Cone (M i j) a e) : Cone M.det (Fintype.card ι*a) e := by
  intro m
  rw [Matrix.det_apply', coeff_sum]
  apply AtMost.sum
  intro p _
  have hh := cone_product Finset.univ (fun i => M (p i) i) (fun i => h _ _)
  have he := (cone_int (τ := τ) (σ := σ) (K := K) (Equiv.Perm.sign p) e).mul hh m
  rw [zero_add,Finset.card_univ] at he
  exact he
end WSlope.Param.Refined

end

section
/-!
# A uniform arity for each input rank

With rank one or zero use ten labels, and with rank two use thirteen.
The general rule uses three times the ceiling binary logarithm plus
twelve. The number of coordinates per multiaffine relation is at most
32768 times the cube of the adjusted rank.
-/

namespace WSlope.Param

def sizeForRank (d : Nat) :=
  if d ≤ 1 then 10
  else if d = 2 then 13
  else logSize ((d-1).log2 + 1)

theorem rank_arity (d : Nat) :
    Count (sizeForRank d) (max 1 d) (2^sizeForRank d) := by
  unfold sizeForRank
  split
  · rename_i h
    rw [max_eq_left h]
    exact rank_one_count
  split
  · rename_i h
    subst d
    exact rank_two_count
  apply logarithmic_count
  have hh : d-1 < 2^((d-1).log2+1) := Nat.lt_log2_self
  omega

end WSlope.Param

end

/-!
# Two determinant presentations with complementary degrees

The parameter models are λ det(I + C D) and λ det(C + D). A coefficient
of displacement mass m has parameter degrees bounded by 1+m and
1+sd−m, respectively. Their sum is at most sd+2 including zero entries.
-/

noncomputable section
namespace WSlope.Param.Refined
open Global MvPolynomial
variable {s d : Nat} {K : Type} [Field K] {R : Type} [CommRing R]

def dualMatrix (z : Coord s d → R) :
    Matrix (Slot s d) (Slot s d) (MvPolynomial (Fin s) R) :=
  Matrix.of fun i j => C (z (some (i,j))) + if i = j then X j.1 else 0

def dualReduced (z : Coord s d → R) : MvPolynomial (Fin s) R :=
  C (z none) * (dualMatrix z).det

def dualModel (s d : Nat) (K : Type) [Field K] (a : Local s d) :
    MvPolynomial (Coord s d) K :=
  coeff (box (Fin s) d a) (dualReduced X)

theorem cone_primal :
    Cone (reduced (X : Coord s d → MvPolynomial (Coord s d) K)) 1 1 := by
  have h : ∀ i j, Cone (smallMatrix (X : Coord s d → MvPolynomial (Coord s d) K) i j) 0 1 := by
    intro i j
    rw [smallMatrix, Matrix.of_apply]
    apply Cone.add
    · split
      · simpa using (cone_int (τ := Coord s d) (σ := Fin s) (K := K) 1 1)
      · simpa using (cone_int (τ := Coord s d) (σ := Fin s) (K := K) 0 1)
    · have hc : Cone (C (X (some (i,j)) : MvPolynomial (Coord s d) K) :
          Nested (Coord s d) (Fin s) K) 1 1 := cone_C (by simp)
      simpa using hc.mul (cone_X j.1 1)
  have hd := cone_det _ h
  have hc : Cone (C (X none : MvPolynomial (Coord s d) K) :
      Nested (Coord s d) (Fin s) K) 1 1 := cone_C (by simp)
  simpa [reduced] using hc.mul hd

theorem cone_dual :
    Cone (dualReduced (X : Coord s d → MvPolynomial (Coord s d) K)) (1+↑(s*d)) (-1) := by
  have h : ∀ i j, Cone (dualMatrix (X : Coord s d → MvPolynomial (Coord s d) K) i j) 1 (-1) := by
    intro i j
    rw [dualMatrix, Matrix.of_apply]
    apply Cone.add
    · exact cone_C (by simp)
    · split
      · simpa using (cone_X (τ := Coord s d) (K := K) j.1 (-1))
      · intro m; simp [AtMost]
  have hd := cone_det _ h
  have hc : Cone (C (X none : MvPolynomial (Coord s d) K) :
      Nested (Coord s d) (Fin s) K) 1 (-1) := cone_C (by simp)
  simpa [dualReduced,Slot] using hc.mul hd

theorem joint_degree (a : Local s d) :
    (model s d K a).totalDegree + (dualModel s d K a).totalDegree ≤ s*d + 2 := by
  have hc := model_degree (K := K) a
  by_cases h : dualModel s d K a = 0
  · rw [h,totalDegree_zero]; omega
  have hh := cone_dual (s := s) (d := d) (K := K) _ h
  by_cases g : model s d K a = 0
  · rw [g,totalDegree_zero]; unfold dualModel; omega
  have hg := cone_primal (s := s) (d := d) (K := K) _ g
  unfold model dualModel
  omega

end WSlope.Param.Refined

end

/-!
# The generic inverse identifies all dual relations

Embed the parameter ring in its fraction field, where the parameter
matrix C is invertible. Use the dual model at the parameters
(λ det C, C⁻¹). An identity there descends to the original parameter
ring by injectivity and remains valid even at singular specializations.
-/

noncomputable section
namespace WSlope.Param.Refined
open Global MvPolynomial
variable {s d : Nat} {K F : Type} [Field K] [Field F]

theorem map_dual (φ : MvPolynomial (Coord s d) K →+* F) (a : Local s d) :
    φ (dualModel s d K a) = coeff (box (Fin s) d a) (dualReduced (φ ∘ X)) := by
  rw [dualModel,← MvPolynomial.coeff_map,dualReduced,dualReduced,map_mul,
      MvPolynomial.map_C, RingHom.map_det]
  congr 3
  apply Matrix.ext
  intro i j
  change MvPolynomial.map φ (dualMatrix X i j) = _
  simp [dualMatrix,apply_ite]

theorem dual_assigned (a : F) (B : Matrix (Slot s d) (Slot s d) F) :
    dualReduced (assigned a B) = C a * (B.map C + localDiagonal s d F).det := by
  have he : dualMatrix (assigned a B) = B.map C + localDiagonal s d F := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [dualMatrix,assigned,localDiagonal,h]
  rw [dualReduced,he]
  rfl

theorem dual_specialization (a : F) (B : Matrix (Slot s d) (Slot s d) F)
    (hb : B.det ≠ 0) :
    ∃ z : Coord s d → F, dualReduced z = reduced (assigned a B) := by
  letI := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hb)
  refine ⟨assigned (a*B.det) (⅟B),?_⟩
  have he : C B.det = (B.map (C : F →+* MvPolynomial (Fin s) F)).det := RingHom.map_det C B
  rw [dual_assigned, reduced_assigned, map_mul,he, mul_assoc,← Matrix.det_mul,
      Matrix.mul_add,← Matrix.map_mul,mul_invOf_self,Matrix.map_one] <;> simp

abbrev Ring (s d : Nat) (K : Type) [Field K] := MvPolynomial (Coord s d) K

def block (s d : Nat) (K : Type) [Field K] :
    Matrix (Slot s d) (Slot s d) (Ring s d K) := Matrix.of fun i j => X (some (i,j))

theorem block_det (s d : Nat) (K : Type) [Field K] :
    (block s d K).det ≠ 0 := by
  let φ : Ring s d K →+* K := MvPolynomial.eval (assigned 1 (1 : Matrix (Slot s d) (Slot s d) K))
  have he : φ.mapMatrix (block s d K) = 1 := by
    ext i j
    simp [block,φ,assigned,Matrix.one_apply]
  intro hz
  have hh := congrArg φ hz
  rw [map_zero,RingHom.map_det,he,Matrix.det_one] at hh
  exact one_ne_zero hh

theorem dual_relation (f : Test (Local s d) K)
    (h : aeval (dualModel s d K) f = 0) : aeval (model s d K) f = 0 := by
  let F := FractionRing (Ring s d K)
  let φ : Ring s d K →+* F := algebraMap _ _
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  let ψ := φ.comp (C : K →+* Ring s d K)
  let A := (block s d K).map φ
  have ha : A.det ≠ 0 := by
    change (φ.mapMatrix (block s d K)).det ≠ 0
    rw [← RingHom.map_det, ← map_zero φ]
    exact hi.ne (block_det s d K)
  obtain ⟨z,hz⟩ := dual_specialization (φ (X none)) A ha
  let ρ := MvPolynomial.eval₂Hom ψ z
  have hr : ρ.comp C = ψ := RingHom.ext fun c => MvPolynomial.eval₂Hom_C _ _ _
  have hs : ρ ∘ X = z := funext fun i => MvPolynomial.eval₂Hom_X' _ _ _
  have ht : φ ∘ X = assigned (φ (X none)) A := by
    funext i
    cases i with
    | none => rfl
    | some a => cases a; rfl
  have hv : ρ ∘ dualModel s d K = φ ∘ model s d K := by
    funext a
    rw [Function.comp_apply,map_dual,hs,hz,← ht,Function.comp_apply,model,
      ← MvPolynomial.coeff_map,map_reduced]
  apply hi
  replace h := congrArg ρ h
  rw [map_zero,aeval_eq_eval₂Hom,MvPolynomial.map_eval₂Hom] at h
  change MvPolynomial.eval₂Hom (ρ.comp C) (ρ ∘ dualModel s d K) f = 0 at h
  rw [hr,hv] at h
  rw [map_zero,aeval_eq_eval₂Hom,MvPolynomial.map_eval₂Hom]
  exact h
end WSlope.Param.Refined

end
