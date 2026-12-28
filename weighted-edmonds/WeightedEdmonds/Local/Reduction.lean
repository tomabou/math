import WeightedEdmonds.Local.Projections

/-!
# Integral scalar lifts of the third group

Each coefficient in the exterior displacement becomes an ordinary
bounded-degree scalar test on the full observation tuple. Its reduction
is exactly the coefficient of the projected response law.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss

variable {s d : Nat} {μ K k E Γ V I : Type} [Fintype μ] [DecidableEq μ]
    [Field K] [Field k] [Field E] [Algebra k E] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ}

def IntegralFace (u : Valuation K Γ) (p : Expansion μ V I K) : Prop :=
  ∀ m, norm u (coeff m p) ≤ 1

omit [Fintype μ] [DecidableEq μ] in
theorem IntegralFace.lifts {p : Expansion μ V I K} (h : IntegralFace u p) :
    ∃ q : Expansion μ V I u.integer, MvPolynomial.map (inc u _) q = p := by
  choose g hg using fun m => Weighted.Gauss.lift (h m)
  refine ⟨∑ m ∈ p.support, monomial m (g m),?_⟩
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_monomial,inc,hg]

def IntegralFace.expansion {p : Expansion μ V I K} (h : IntegralFace u p) :
    Expansion μ V I u.integer := h.lifts.choose

omit [Fintype μ] [DecidableEq μ] in
theorem IntegralFace.spec {p : Expansion μ V I K} (h : IntegralFace u p) :
    MvPolynomial.map (inc u _) h.expansion = p := h.lifts.choose_spec

def IntegralFace.leading {p : Expansion μ V I K} (h : IntegralFace u p)
    (r : Data u k) (y : V → E) : Test I (MvPolynomial μ E) :=
  turn (MvPolynomial.map (slice (algebraMap k E) y)
    (MvPolynomial.map (MvPolynomial.map r.red) h.expansion))

variable {e : Block s μ} {T : Finset μ} {Z : Observation μ d → MvPolynomial V K}
    {a : K} {p : Test (Local s d) K}

theorem raw_integral (h : IntegralFace u (face e T Z a p)) (m : μ →₀ Nat) :
    inc u _ (coeff m (pull e T h.expansion)) =
      aeval (noisy Z a) (coeff m (raw e T p)) := by
  rw [← coeff_map]
  change coeff m (MvPolynomial.map (MvPolynomial.map u.integer.subtype)
    (pull e T h.expansion)) = _
  rw [map_pull]
  have he := h.spec
  unfold inc at he
  rw [he,pull_face,coeff_map]
  rfl

def test (r : Data u k) (h : IntegralFace u (face e T Z a p)) (m : μ →₀ Nat) :
    (r.test (noisy Z a)).integer :=
  ⟨coeff m (raw e T p),by
    change norm u (aeval (noisy Z a) (coeff m (raw e T p))) ≤ 1
    rw [← raw_integral h m]
    exact integral _⟩

theorem test_degree (r : Data u k) (h : IntegralFace u (face e T Z a p)) (m : μ →₀ Nat) :
    (test r h m).val.totalDegree ≤ p.totalDegree :=
  raw_degree e T p m

theorem reduced_law (r : Data u k) (y : V → E)
    (h : IntegralFace u (face e T Z a p)) (m : μ →₀ Nat) :
    slice (algebraMap k E) y (r.residue (noisy Z a) (test r h m)) =
      coeff m (law e T (h.leading r y)) := by
  rw [r.residue_spec _ _ _ (raw_integral h m),IntegralFace.leading,
    ← slice_pull,← map_pull,coeff_map,coeff_map]

end WSlope.High

end

/-!
# Specialization at the zero exterior displacement

At zero the projected noisy block is the ordinary block restriction of
the chart. The integral test is precisely the originally normalized
local test. Only its ordinary numerical response needs a rank hypothesis.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss

variable {s d : Nat} {μ K k E Γ V : Type} [Fintype μ] [DecidableEq μ]
    [Field K] [Field k] [Field E] [Algebra k E] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ}

omit [Fintype μ] in
theorem splice_zero (e : Block s μ) (j : Local s d) : splice e j 0 = insertLocal e j := by
  funext i
  by_cases hi : i ∈ Set.range e
  · simp [splice,hi]
  · simp [splice,hi,insertLocal_zero _ _ hi]

theorem extRows_zero {R : Type} [CommRing R] (e : Block s μ) (T : Finset μ)
    (U : Exponents μ d → R) (j : Local s d) :
    coeff 0 (externalRows e T U j) = U (insertLocal e j) := by
  have hb : box μ d 0 = 0 := by ext i; simp [box]
  rw [← hb,externalRows,pack_coeff,splice_zero]
  simp

def restricted (e : Block s μ) (Z : Observation μ d → MvPolynomial V K) :
    Local s d → MvPolynomial V K := fun i => Z (.inl (insertLocal e i))

theorem face_zero (e : Block s μ) (T : Finset μ) (Z : Observation μ d → MvPolynomial V K)
    (a : K) (p : Test (Local s d) K) :
    coeff 0 (face e T Z a p) = aeval (noisy (restricted e Z) a) p := by
  rw [← constantCoeff_eq]
  induction p using MvPolynomial.induction_on with
  | C c => simp [face]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul,aeval_X,face,eval₂Hom_X',map_add,constantCoeff_C,
      constantCoeff_eq,coeff_map,extRows_zero]
    rfl

variable {e : Block s μ} {T : Finset μ} {Z : Observation μ d → MvPolynomial V K}
    {a : K} {p : Test (Local s d) K}

theorem origin_integral (r : Data u k) (h : IntegralFace u (face e T Z a p)) :
    r.test (noisy (restricted e Z) a) p ≤ 1 := by
  rw [Data.test_apply,← face_zero e T]
  exact h 0

theorem origin_reduced (r : Data u k) (y : V → E)
    (h : IntegralFace u (face e T Z a p))
    (p₀ : (r.test (noisy (restricted e Z) a)).integer) (hp : p₀.val = p) :
    MvPolynomial.map (eval (0 : μ → E)) (h.leading r y) =
      slice (algebraMap k E) y (r.residue (noisy (restricted e Z) a) p₀) := by
  have hf : inc u _ (coeff 0 h.expansion) = aeval (noisy (restricted e Z) a) p₀.val := by
    rw [hp,← face_zero e T,← coeff_map,h.spec]
  rw [IntegralFace.leading,turn_zero,eval_zero,constantCoeff_eq,coeff_map,coeff_map,
    r.residue_spec _ _ _ hf]

end WSlope.High

end

/-!
# A bounded family of normalized tests supplies the high-position hypothesis

The inputs are local scalar tests with their actual common order removed,
a degree bound, the global lower bounds on all exterior displacements
and ordinary response injectivity on the undisplaced chart. The output
is the family of laws of the third group, the corresponding bounded
scalar lifts and the lower-position statement for either window.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss Weighted.Hasse Weighted.Pivot
  WeightedCube.Carrier.Slot Module

variable {s d B : Nat} {μ ι K k E Γ V : Type} [Fintype μ] [DecidableEq μ]
    [Field K] [Field k] [Field E] [Algebra k E] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k}
    {Z : Observation μ d → MvPolynomial V K} {a : K}

structure Normalized (s : Nat) (ι : Type) (r : Data u k)
    (Z : Observation μ d → MvPolynomial V K) (a : K) (B : Nat) where
  localTest : ∀ e : Block s μ, ι → (r.test (noisy (restricted e Z) a)).integer
  degree : ∀ e i, (localTest e i).val.totalDegree ≤ B
  bound : ∀ e T i, IntegralFace u (face e T Z a (localTest e i).val)

namespace Normalized

variable (P : Normalized s ι r Z a B)

def detectsAt (y : V → E) : Prop :=
  ∀ e, Good (Known s d) (fun i =>
    slice (algebraMap k E) y (r.residue (noisy (restricted e Z) a) (P.localTest e i)))

def family (y : V → E) : Family s d μ ι E :=
  fun e T i => (P.bound e T i).leading r y

def scalar (e : Block s μ) (T : Finset μ) (i : ι) (m : μ →₀ Nat) :
    (r.test (noisy Z a)).integer := test r (P.bound e T i) m

theorem scalar_degree (e : Block s μ) (T : Finset μ) (i : ι) (m : μ →₀ Nat) :
    (P.scalar e T i m).val.totalDegree ≤ B :=
  (test_degree _ _ _).trans (P.degree e i)

theorem scalar_law (y : V → E) (e : Block s μ) (T : Finset μ) (i : ι) (m : μ →₀ Nat) :
    slice (algebraMap k E) y (r.residue (noisy Z a) (P.scalar e T i m)) =
      coeff m (law e T (P.family y e T i)) :=
  reduced_law _ _ _ _

theorem regular {y : V → E} (h : P.detectsAt y) : Regular (P.family y) := by
  intro e T _
  have he : mapTests (eval (0 : μ → E)) (P.family y e T) =
      fun i => slice (algebraMap k E) y
        (r.residue (noisy (restricted e Z) a) (P.localTest e i)) :=
    funext fun i => origin_reduced r y (P.bound e T i) (P.localTest e i) rfl
  rw [he]
  exact h e

theorem third_lifted (y : V → E) :
    ∀ f ∈ Third (P.family y), ∃ p : (r.test (noisy Z a)).integer, p.val.totalDegree ≤ B ∧
      slice (algebraMap k E) y (r.residue (noisy Z a) p) = f := by
  rintro _ ⟨e,T,_,i,m,rfl⟩
  exact ⟨P.scalar e T i m,P.scalar_degree e T i m,P.scalar_law y e T i m⟩

variable {Ω H : Type} [LinearOrder Ω] [Field H] [Infinite H] [Algebra E H]
    {A : Finset Ω} {Z' : Entry (n := d) A → MvPolynomial V K}
    (P' : Normalized s ι r Z' a B)
    {S : Set (MvPolynomial (Entry (n := d) A) E)}
    {U J : Type} [Fintype J] [DecidableEq J]
    {b : Basis J K (restrictTotalDegree (Entry (n := d) A) K B)}
    {Y : Entry (n := d) A → MvPolynomial U K} {w : Window u b Y a} {y : V → E}

theorem retained (hs : 0 < s) (hc : Closed S) (hg : Graded S) (hr : P'.detectsAt y)
    (hi : Third (P'.family y) ⊆ S) :
    ∀ v ∈ space H hc hg, (∀ i ∈ lower A d s, v i = 0) → v = 0 :=
  retained_determined hs hc hg (P'.regular hr) (includes_of_subset hi)

theorem window (m : w.Match Z') (hs : 0 < s) (hr : P'.detectsAt y) :
    ∀ v ∈ m.plane r y H, (∀ i ∈ lower A d s, v i = 0) → v = 0 :=
  window_determined m _ _ hs (P'.regular hr) (P'.third_lifted y)

end Normalized
end WSlope.High

end

/-!
# Splitting a displacement into block and exterior coordinates

This proof compares two actual coefficient extractions. Each interior
exponent moves by the given embedding. Exterior coordinates outside
the selected set, or occupied by the block itself, are set to zero.
All identities hold over arbitrary commutative coefficient rings.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial
open scoped Classical

variable {s : Nat} {μ R : Type} [DecidableEq μ] [CommRing R]

def atom (e : Block s μ) (T : Finset μ) (i : μ) : MvPolynomial (Fin s) (MvPolynomial μ R) :=
  if h : i ∈ Set.range e then X h.choose else if i ∈ T then C (X i) else 0

def distribute (e : Block s μ) (T : Finset μ) :
    MvPolynomial μ R →+* MvPolynomial (Fin s) (MvPolynomial μ R) :=
  eval₂Hom (C.comp C) (atom e T)

theorem atom_inside (e : Block s μ) (T : Finset μ) (j : Fin s) :
    atom (R := R) e T (e j) = X j := by
  have h : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [atom,dif_pos h,e.injective h.choose_spec]

def Allowed (e : Block s μ) (T : Finset μ) (v : μ →₀ Nat) :=
  ∀ i, (i ∉ T ∨ i ∈ Set.range e) → v i = 0

omit [DecidableEq μ] in
theorem allowed_outside {e : Block s μ} {T : Finset μ} {i : μ} (hi : i ∉ Set.range e)
    (ht : i ∈ T) (v : μ →₀ Nat) :
    Allowed e T (v - Finsupp.single i 1) ↔ Allowed e T v := by
  classical
  have he (j : μ) (hj : j ∉ T ∨ j ∈ Set.range e) : i ≠ j := by
    intro h
    subst j
    exact hj.elim (fun a => a ht) hi
  constructor <;> intro h j hj <;> simpa [Finsupp.tsub_apply,Finsupp.single_apply,he j hj] using h j hj

theorem sub_inside (e : Block s μ) (v : μ →₀ Nat) (b : Fin s →₀ Nat) (j : Fin s)
    (hv : v (e j) = 0) :
    v + Finsupp.mapDomain e (b - Finsupp.single j 1) =
      (v + Finsupp.mapDomain e b) - Finsupp.single (e j) 1 := by
  ext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    by_cases hh : j = k
    · subst k
      simp [Finsupp.mapDomain_apply e.injective,Finsupp.tsub_apply,hv]
    · simp [Finsupp.mapDomain_apply e.injective,Finsupp.tsub_apply,hh]
  · have hne : e j ≠ i := fun hi => h ⟨j,hi⟩
    simp [Finsupp.mapDomain_notin_range _ _ h,Finsupp.tsub_apply,hne]

theorem sub_outside {e : Block s μ} (v : μ →₀ Nat) (b : Fin s →₀ Nat) {i : μ}
    (hi : i ∉ Set.range e) :
    v - Finsupp.single i 1 + Finsupp.mapDomain e b =
      (v + Finsupp.mapDomain e b) - Finsupp.single i 1 := by
  ext j
  by_cases h : i = j
  · subst j
    simp [Finsupp.mapDomain_notin_range _ _ hi,Finsupp.tsub_apply]
  · simp [Finsupp.tsub_apply,h]

end WSlope.High

end

/-!
# Coefficient formula on the distributed polynomial
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial
open scoped Classical

variable {s : Nat} {μ R : Type} [DecidableEq μ] [CommRing R]

theorem distributed (e : Block s μ) (T : Finset μ) (p : MvPolynomial μ R)
    (b : Fin s →₀ Nat) (v : μ →₀ Nat) :
    coeff v (coeff b (distribute e T p)) =
      if Allowed e T v then coeff (v + Finsupp.mapDomain e b) p else 0 := by
  induction p using MvPolynomial.induction_on generalizing b v with
  | C a =>
    rw [distribute,eval₂Hom_C,RingHom.comp_apply,coeff_C]
    have he : 0 = v + Finsupp.mapDomain e b ↔ v = 0 ∧ b = 0 := by
      rw [eq_comm,add_eq_zero]
      exact and_congr_right fun _ => ⟨fun h => Finsupp.mapDomain_injective e.injective
        (h.trans Finsupp.mapDomain_zero.symm),by rintro rfl; exact Finsupp.mapDomain_zero⟩
    rw [coeff_C]
    simp only [he]
    by_cases hb : b = 0
    · subst b
      simp only [ite_true,coeff_C]
      by_cases hv : v = 0
      · subst v; simp [Allowed]
      · simp [hv,Ne.symm hv]
    · simp [hb,Ne.symm hb]
  | add p q hp hq =>
    rw [map_add,coeff_add,coeff_add,hp,hq,coeff_add]
    split <;> simp
  | mul_X p i hp =>
    rw [map_mul,show distribute e T (X i : MvPolynomial μ R) = atom e T i from
      eval₂Hom_X' _ _ _]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [atom_inside,coeff_mul_X',coeff_mul_X']
      by_cases hv : Allowed e T v
      · have hz := hv (e j) (Or.inr ⟨j,rfl⟩)
        have hm : e j ∈ (v + Finsupp.mapDomain e b).support ↔ j ∈ b.support := by
          simp [Finsupp.mapDomain_apply e.injective,hz]
        rw [if_pos hv,if_congr hm rfl rfl]
        by_cases hj : j ∈ b.support
        · rw [if_pos hj,if_pos hj,hp,if_pos hv,sub_inside e v b j hz]
        · rw [if_neg hj,if_neg hj,coeff_zero]
      · rw [if_neg hv]
        split
        · rw [hp,if_neg hv]
        · rw [coeff_zero]
    · rw [atom,dif_neg hi,coeff_mul_X']
      simp only [Finsupp.mem_support_iff,Finsupp.add_apply,
        Finsupp.mapDomain_notin_range _ _ hi,add_zero]
      by_cases ht : i ∈ T
      · rw [if_pos ht,mul_comm (distribute e T p),coeff_C_mul,mul_comm (X i),
          coeff_mul_X']
        simp only [Finsupp.mem_support_iff]
        by_cases hv : v i ≠ 0
        · rw [if_pos hv,if_pos hv,hp,sub_outside v b hi]
          simp only [allowed_outside hi ht]
        · rw [if_neg hv,if_neg hv,ite_self]
      · rw [if_neg ht,mul_zero,coeff_zero,coeff_zero]
        split
        · rename_i hv
          rw [if_neg (not_not_intro (hv i (Or.inl ht)))]
        · rfl

end WSlope.High

end

/-!
# Compatible bounded boxes

On a polynomial of bounded individual degree the projection used in
the high-position argument is exactly coefficient extraction on the
distributed polynomial. No extra labels or formal table values occur.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial
open scoped Classical

variable {s d : Nat} {μ R : Type} [Fintype μ] [DecidableEq μ] [CommRing R]

theorem allowed_box (e : Block s μ) (T : Finset μ) (v : Exponents μ d) :
    Allowed e T (box μ d v) ↔ supp v ⊆ T ∧ ∀ j, v (e j) = 0 := by
  constructor
  · intro h
    refine ⟨?_,fun j => Fin.ext (h _ (Or.inr ⟨j,rfl⟩))⟩
    intro i hi
    by_contra hn
    exact (supp_mem _ _).mp hi (Fin.ext (h i (Or.inl hn)))
  · rintro ⟨hv,hz⟩ i (hi|⟨j,rfl⟩)
    · have he : v i = 0 := by
        by_contra hn
        exact hi (hv ((supp_mem _ _).mpr hn))
      rw [box_apply,he]
      rfl
    · rw [box_apply,hz]
      rfl

theorem split_box (e : Block s μ) (j : Local s d) (v : Exponents μ d)
    (h : ∀ k, v (e k) = 0) :
    box μ d v + Finsupp.mapDomain e (box (Fin s) d j) = box μ d (splice e j v) := by
  ext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hi
    rw [Finsupp.add_apply,Finsupp.mapDomain_apply e.injective,box_apply,box_apply,box_apply,
      h,splice_local]
    simp
  · rw [Finsupp.add_apply,Finsupp.mapDomain_notin_range _ _ hi,add_zero,box_apply,box_apply]
    simp [splice,hi]

theorem distributed_box (e : Block s μ) (T : Finset μ) (p : MvPolynomial μ R)
    (hp : WeightedCube.Table.Bounded d p) (j : Local s d) :
    coeff (box (Fin s) d j) (distribute e T p) =
      externalRows e T (fun v => coeff (box μ d v) p) j := by
  apply MvPolynomial.ext
  intro v
  rw [distributed,externalRows]
  by_cases hv : v ∈ Set.range (box μ d)
  · obtain ⟨b,rfl⟩ := hv
    rw [pack_coeff]
    simp only [allowed_box]
    split
    · rename_i h
      rw [split_box e j b h.2]
    · rfl
  · rw [pack_other _ _ _ hv]
    split
    · by_contra hn
      apply hv
      apply (box_range v).mpr
      intro i
      have he := (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans (hp i)
      rw [Finsupp.add_apply] at he
      exact (Nat.le_add_right _ _).trans he
    · rfl

end WSlope.High

end

/-!
# Bounded coefficient arrays in the carrier's indexing

The same local polynomial can be stored with labels in A, or with
the ambient labels and zero extensions of each exponent. This identifies
the projected row formula with the actual observation tuple.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier

variable {s d : Nat} {Ω R : Type} [DecidableEq Ω] [CommRing R] {A : Finset Ω}

theorem named_rows (A : Finset Ω) (b : Ω → R) (p : MvPolynomial Ω R) :
    rename Subtype.val (localize (label A) b p) = localize (active A) b p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [localize]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul]
    by_cases hi : i ∈ A
    · simp [localize,point,fill,label_of_mem A hi,active,hi]
    · simp [localize,point,fill,label,active,hi]

theorem data_coeff (A : Finset Ω) (b : Ω → R) (p : MvPolynomial Ω R) (v : Rows A d) :
    coeff (box A d v) (localize (label A) b p) = data A d b p (.inl v) := by
  change _ = coeff (Finsupp.mapDomain (Subtype.val : A → Ω) (box A d v))
    (localize (active A) b p)
  rw [← named_rows,coeff_rename_mapDomain _ Subtype.val_injective]

theorem data_projected [Nontrivial R] (e : Block s A) (T : Finset A) (j : Local s d)
    (b : Ω → R) (p : MvPolynomial Ω R) (hp : Bounded d p) :
    coeff (box (Fin s) d j) (distribute e T (localize (label A) b p)) =
      externalRows e T (data A d b p ∘ Sum.inl) j := by
  rw [distributed_box e T _ (hp.local _ (label_distinct A) b)]
  simp only [data_coeff]
  rfl

end WSlope.High

end

/-!
# The exterior displacement acts on the center

Splitting into selected and exterior labels commutes with expansion
at a point. A requested block at a displaced center is therefore
computed by evaluating the transverse coefficient polynomials.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier

variable {s d : Nat} {Ω μ R : Type} [DecidableEq μ] [DecidableEq Ω] [CommRing R]
    {A : Finset Ω}

def trim (e : Block s μ) : MvPolynomial μ R →+* MvPolynomial (Fin s) R :=
  eval₂Hom C (fun i => if h : i ∈ Set.range e then X h.choose else 0)

def sideVar (e : Block s μ) (T : Finset μ) (i : μ) : MvPolynomial μ R :=
  if i ∈ Set.range e then 0 else if i ∈ T then X i else 0

def side (e : Block s A) (T : Finset A) (i : Ω) : MvPolynomial A R :=
  if h : i ∈ A then sideVar e T ⟨i,h⟩ else 0

theorem side_map {S : Type} [CommRing S] (φ : R →+* S)
    (e : Block s A) (T : Finset A) (i : Ω) :
    MvPolynomial.map φ (side e T i) = side e T i := by
  simp only [side,sideVar]
  split_ifs <;> simp

theorem trim_distribute (e : Block s μ) (p : MvPolynomial μ R) :
    MvPolynomial.map constantCoeff (distribute e ∅ p) = trim e p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [distribute,trim]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul]
    simp only [distribute,trim,atom,eval₂Hom_X']
    split_ifs <;> simp_all

theorem trim_coeff [Nontrivial R] (e : Block s A) (j : Local s d)
    (b : Ω → R) (p : MvPolynomial Ω R) (hp : Bounded d p) :
    coeff (box (Fin s) d j) (trim e (localize (label A) b p)) =
      data A d b p (.inl (insertLocal e j)) := by
  rw [← trim_distribute,coeff_map,data_projected e ∅ j b p hp,constantCoeff_eq,extRows_zero]
  rfl

theorem distribute_center (e : Block s A) (T : Finset A) (b : Ω → R) (p : MvPolynomial Ω R) :
    distribute e T (localize (label A) b p) =
      trim e (localize (label A) (fun i => C (b i) + side e T i) (MvPolynomial.map C p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [localize,distribute,trim]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,map_mul]
    by_cases h : i ∈ A
    · simp only [localize,distribute,trim,eval₂Hom_X',point,fill,label_of_mem A h,
        map_add,eval₂Hom_C,atom,side,dif_pos h,sideVar,RingHom.comp_apply,map_X]
      split_ifs <;> simp
    · simp [localize,distribute,trim,point,fill,label,side,h]

theorem moved_center [Nontrivial R] (e : Block s A) (T : Finset A) (j : Local s d)
    (b : Ω → R) (p : MvPolynomial Ω R) (hp : Bounded d p) :
    externalRows e T (data A d b p ∘ Sum.inl) j =
      data A d (fun i => C (b i) + side e T i) (MvPolynomial.map C p)
        (.inl (insertLocal e j)) := by
  rw [← data_projected e T j b p hp,distribute_center,trim_coeff e j _ _ (hp.map C)]

end WSlope.High

end

/-!
# From the full carrier to a constrained reference chart

The chart with a second family of exterior displacements is obtained
from the full chart by an integral polynomial substitution. This works
even when some labels appear in both displacement families.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier

variable {s d : Nat} {Ω R K : Type} [DecidableEq Ω] [CommRing R] [Field K]
    {A : Finset Ω}

def motionAtom (e : Block s A) (T : Finset A) (J : Finset Ω) (i : Ω) :
    MvPolynomial A (MvPolynomial Ω R) :=
  (if i ∈ J then (C (X i) : MvPolynomial A (MvPolynomial Ω R)) else 0) + side e T i

def motion (e : Block s A) (T : Finset A) (J : Finset Ω) :
    MvPolynomial Ω R →+* MvPolynomial A (MvPolynomial Ω R) :=
  eval₂Hom (C.comp C) (motionAtom e T J)

variable [Fintype Ω]

theorem motion_point (e : Block s A) (T : Finset A) (J : Finset Ω) (b : Ω → R) :
    motion e T J ∘ point (active Finset.univ) b =
      fun i => C (point (active J) b i) + side e T i := by
  funext i
  by_cases hi : i ∈ J
  · simp [motion,motionAtom,point,active,fill,hi,add_assoc]
  · simp [motion,motionAtom,point,active,fill,hi]

theorem motion_samples (e : Block s A) (T : Finset A) (J : Finset Ω) (b : Ω → K)
    (p : MvPolynomial Ω K) (hp : Bounded d p) (j : Local s d) :
    motion e T J (restricted e (samples A Finset.univ d b p) j) =
      externalRows e T (samples A J d b p ∘ Sum.inl) j := by
  have he : motion e T J ∘ samples A Finset.univ d b p =
      data A d (fun i => C (point (active J) b i) + side e T i)
        (MvPolynomial.map C (MvPolynomial.map C p)) := by
    rw [map_samples,motion_point,map_map]
    have hc : (motion (R := K) e T J).comp C = C.comp C :=
      RingHom.ext fun x => eval₂Hom_C _ _ _
    rw [hc]
  exact (congrFun he (.inl (insertLocal e j))).trans
    (moved_center e T j _ _ (hp.map C)).symm

end WSlope.High

end

/-!
# Integral motion with independent local errors

The new exterior displacement variables pass through to the center
substitution. None of the local noise coordinates is changed.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss

variable {s d : Nat} {Ω R S K : Type} [DecidableEq Ω] [CommRing R] [CommRing S]
    [Field K] {A : Finset Ω}

def addNoise (e : Block s A) (T : Finset A) (J : Finset Ω) :
    MvPolynomial (Ω ⊕ Local s d) R →+* Expansion A Ω (Local s d) R :=
  eval₂Hom (C.comp C) (Sum.elim
    (fun i => (if i ∈ J then
      (C (X (.inl i)) : Expansion A Ω (Local s d) R) else 0) + side e T i)
    (fun j => C (X (.inr j))))

theorem map_addNoise (e : Block s A) (T : Finset A) (J : Finset Ω) (φ : R →+* S)
    (p : MvPolynomial (Ω ⊕ Local s d) R) :
    MvPolynomial.map (MvPolynomial.map φ) (addNoise e T J p) =
      addNoise e T J (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [addNoise]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,map_X]
    cases i with
    | inl i => by_cases hi : i ∈ J <;> simp [addNoise,hi,side_map]
    | inr j => simp [addNoise]

theorem noise_chart (e : Block s A) (T : Finset A) (J : Finset Ω) (p : MvPolynomial Ω K) :
    addNoise (d := d) e T J (rename Sum.inl p) =
      MvPolynomial.map (chartIn (Local s d) K Ω) (motion e T J p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [motion,addNoise,chartIn]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X _ i hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,rename_X]
    by_cases hi : i ∈ J <;> simp [addNoise,motion,motionAtom,hi,side_map,chartIn]

variable [Fintype Ω]

theorem moved_face (e : Block s A) (T : Finset A) (J : Finset Ω) (b : Ω → K)
    (p : MvPolynomial Ω K) (hp : Bounded d p) (a : K) (q : Test (Local s d) K) :
    addNoise e T J (aeval (noisy (restricted e (samples A Finset.univ d b p)) a) q) =
      face e T (samples A J d b p) a q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [addNoise,face]
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X _ j hf =>
    rw [map_mul,map_mul,hf,map_mul,aeval_X,noisy,map_add,noise_chart,
      motion_samples e T J b p hp j,map_mul]
    simp only [face,eval₂Hom_X',addNoise,eval₂Hom_C,RingHom.comp_apply,Sum.elim_inr,map_mul]

end WSlope.High

end

/-!
# The global lower bound gives all the required lifts

The only input inequality concerns the ordinary block on the full
ambient chart. Every restricted chart and every exterior displacement
inherits the inequality, including displacements repeated in the chart.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial WeightedCube.Table WeightedCube.Carrier Weighted.Gauss

variable {s d B : Nat} {Ω K k Γ ι : Type} [DecidableEq Ω] [Fintype Ω]
    [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {A : Finset Ω} {b : Ω → K}
    {p : MvPolynomial Ω K} {a : K}

abbrev blockPoint (e : Block s A) (J : Finset Ω) (d : Nat) (b : Ω → K)
    (p : MvPolynomial Ω K) := restricted e (samples A J d b p)

theorem integral_face (hp : Bounded d p) (e : Block s A) (T : Finset A)
    (J : Finset Ω) (q : Test (Local s d) K)
    (h : norm u (aeval (noisy (blockPoint e Finset.univ d b p) a) q) ≤ 1) :
    IntegralFace u (face e T (samples A J d b p) a q) := by
  obtain ⟨g,hg⟩ := Weighted.Gauss.lift h
  intro m
  rw [← moved_face e T J b p hp a q,← hg,← map_addNoise,coeff_map]
  exact integral _

structure GlobalTests (s : Nat) (ι : Type) (r : Data u k) (A : Finset Ω) (b : Ω → K)
    (p : MvPolynomial Ω K) (d : Nat) (a : K) (B : Nat) where
  probe : ∀ e : Block s A, ι → (r.test (noisy (blockPoint e Finset.univ d b p) a)).integer
  degree : ∀ e i, (probe e i).val.totalDegree ≤ B

namespace GlobalTests

variable (Q : GlobalTests s ι r A b p d a B)

def atChart (hp : Bounded d p) (J : Finset Ω) :
    Normalized s ι r (samples A J d b p) a B where
  localTest e i :=
    ⟨(Q.probe e i).val,origin_integral r
      (integral_face hp e ∅ J (Q.probe e i).val (Q.probe e i).property)⟩
  degree := Q.degree
  bound e T i := integral_face hp e T J (Q.probe e i).val (Q.probe e i).property

def GoodCenter : Prop :=
  ∀ e, Good (Known s d) (fun i => slice (RingHom.id k) (0 : Ω → k)
    (r.residue (noisy (blockPoint e Finset.univ d b p) a) (Q.probe e i)))

end GlobalTests
end WSlope.High

end

/-!
# Homogeneity of a normalized test on an open interval

At a representative a the actual scalar test is already normalized.
Endpoint bounds after multiplying by (a / c)^j force every surviving
noise coefficient to have degree j. This includes the zero residue.
-/

noncomputable section
namespace WSlope.High

open MvPolynomial Weighted.Gauss

variable {I V K Γ k E : Type} [Field K] [Field k] [Field E] [Algebra k E]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation K Γ} {r : Data u k}
    {l a t : K} {j : ℕ}

def Edge (r : Data u k) (Z : I → MvPolynomial V K) (a c : K) (j : Nat)
    (p : MvPolynomial I K) : Prop :=
  r.test (noisy Z c) (C ((a / c)^j) * p) ≤ 1

theorem Edge.bound {Z : I → MvPolynomial V K} {p : MvPolynomial I K}
    {c : K} (hc : c ≠ 0) (h : Edge r Z a c j p) :
    norm u (aeval (noisy Z c) (C (a^j) * p)) ≤ u c ^ j := by
  have he : C (a^j) * p = C (c^j) * (C ((a / c)^j) * p) := by
    rw [← mul_assoc,← map_mul,← mul_pow,mul_div_cancel₀ a hc]
  rw [he]
  change r.test (noisy Z c) _ ≤ _
  rw [map_mul,r.test_C,map_pow]
  exact mul_le_of_le_one_right zero_le' h

theorem edge_pure {Z : I → MvPolynomial V K}
    (ht : t ≠ 0) (hta : u t < u a) (hal : u a < u l)
    (p : (r.test (noisy Z a)).integer)
    (hl : Edge r Z a l j p.val) (hr : Edge r Z a t j p.val) :
    Pure (r.residue (noisy Z a) p) j := by
  have hn := u.pos_iff.mp (((u.pos_iff.mpr ht).trans hta).trans hal)
  intro d hd
  apply entry_same Z _ ht hta hal (hl.bound hn) (hr.bound ht) d
  rw [map_mul,aeval_C]
  change u (coeff d (C (a^j) * aeval (noisy Z a) p.val)) = _
  rw [coeff_C_mul,u.map_mul,u.map_pow,
    (r.coeff_unit (noisy Z a) p d).mp hd,mul_one]

open Global WeightedCube.Table WeightedCube.Carrier

variable {s d : Nat} {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {A : Finset Ω} {b : Ω → K} {p : MvPolynomial Ω K}

theorem move_test (r : Data u k) (hp : Bounded d p) (e : Block s A) (T : Finset A)
    (J : Finset Ω) (m : A →₀ ℕ) (q : Test (Local s d) K)
    (h : r.test (noisy (blockPoint e Finset.univ d b p) a) q ≤ 1) :
    r.test (noisy (samples A J d b p) a) (coeff m (raw e T q)) ≤ 1 :=
  (test r (integral_face hp e T J q h) m).property

theorem move_edge (hp : Bounded d p) (e : Block s A) (T : Finset A)
    (J : Finset Ω) (m : A →₀ ℕ) (q : Test (Local s d) K)
    (h : Edge r (blockPoint e Finset.univ d b p) a t j q) :
    Edge r (samples A J d b p) a t j (coeff m (raw e T q)) := by
  have he := move_test r hp e T J m _ h
  rw [map_mul,show raw e T (C ((a/t)^j) : Test (Local s d) K) = C (C ((a/t)^j)) from
    eval₂Hom_C _ _ _, coeff_C_mul] at he
  exact he

end WSlope.High

end
