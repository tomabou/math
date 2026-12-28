import WeightedEdmonds.Search.Panels

/-!
Primitive integer equations. Clear the denominators of a nonzero rational
polynomial, then minimize the magnitude of a chosen nonzero coefficient
among integer representatives of its rational line. No prime can divide
all coefficients of this minimum.
-/
noncomputable section
namespace Cost.Integral
open MvPolynomial

variable {σ : Type} {f : MvPolynomial σ ℚ}

def over (k : Type) [Field k] (g : MvPolynomial σ ℤ) :=
  MvPolynomial.map (Int.castRingHom k) g

theorem over_coeff (k : Type) [Field k] (g : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    coeff m (over k g) = ((coeff m g : ℤ) : k) := MvPolynomial.coeff_map ..

theorem from_coefficients {S : Finset (σ →₀ ℕ)} (a : (σ →₀ ℕ) → ℤ)
    (h : ∀ i, i ∉ S → a i = 0) : ∃ g : MvPolynomial σ ℤ, ∀ i, coeff i g = a i := by
  classical
  refine ⟨∑ i ∈ S, monomial i (a i),?_⟩
  intro i
  rw [coeff_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [coeff_monomial,hj]
  · intro hi
    simp [h i hi]

theorem clear (f : MvPolynomial σ ℚ) :
    ∃ (g : MvPolynomial σ ℤ) (a : ℚ), a ≠ 0 ∧ over ℚ g = C a * f := by
  classical
  let D := ∏ m ∈ f.support, (coeff m f).den
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _
  have ex (i : σ →₀ ℕ) : ∃ z : ℤ, (z : ℚ) = D * coeff i f := by
    by_cases h : i ∈ f.support
    · obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem (fun m => (coeff m f).den) h
      refine ⟨(coeff i f).num * u,?_⟩
      change D = _ at hu
      rw [hu,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]
      rw [mul_assoc,mul_comm (coeff i f)]
    · exact ⟨0,by simp [notMem_support_iff.mp h]⟩
  choose z hz using ex
  obtain ⟨g,hg⟩ := from_coefficients (S := f.support) z fun i h => by
    have he := hz i
    rw [notMem_support_iff.mp h,mul_zero] at he
    exact Int.cast_eq_zero.mp he
  refine ⟨g,D,by exact_mod_cast hd,?_⟩
  ext i
  rw [over_coeff,hg,hz,coeff_C_mul]

theorem divide (g : MvPolynomial σ ℤ) {p : ℕ} (hp : p ≠ 0)
    (h : ∀ m, (p : ℤ) ∣ coeff m g) :
    ∃ q : MvPolynomial σ ℤ, (∀ m, coeff m g = p * coeff m q) ∧
      over ℚ g = C (p : ℚ) * over ℚ q := by
  choose z hz using h
  obtain ⟨q,hq⟩ := from_coefficients (S := g.support) z fun i hi => by
    have he := hz i
    rw [notMem_support_iff.mp hi] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hp)
  refine ⟨q,fun m => by rw [hq,hz],?_⟩
  ext m
  rw [over_coeff,coeff_C_mul,over_coeff,hq,hz,Int.cast_mul,Int.cast_natCast]

end Cost.Integral

end

/-! A single primitive representative with nonzero reductions in all fields. -/
noncomputable section
namespace Cost.Integral
open MvPolynomial

variable {σ : Type} {f : MvPolynomial σ ℚ} {g : MvPolynomial σ ℤ}

structure Lift (f : MvPolynomial σ ℚ) (g : MvPolynomial σ ℤ) : Prop where
  line : ∃ a : ℚ, a ≠ 0 ∧ over ℚ g = C a * f
  nonzero : ∀ k : Type, [Field k] → over k g ≠ 0

theorem primitive (h : f ≠ 0) : ∃ g, Lift f g := by
  classical
  obtain ⟨m,hm⟩ := support_nonempty.mpr h
  let p (r : ℕ) := ∃ (g : MvPolynomial σ ℤ) (a : ℚ),
    a ≠ 0 ∧ over ℚ g = C a * f ∧ (coeff m g).natAbs = r
  have hex : ∃ r, p r := by
    obtain ⟨g,a,ha,he⟩ := clear f
    exact ⟨_,g,a,ha,he,rfl⟩
  obtain ⟨g,a,ha,he,hn⟩ := Nat.find_spec hex
  refine ⟨g,⟨a,ha,he⟩,?_⟩
  have hm' : coeff m g ≠ 0 := by
    intro hz
    have ht := congrArg (coeff m) he
    rw [over_coeff,coeff_C_mul,hz,Int.cast_zero] at ht
    exact mul_ne_zero ha (mem_support_iff.mp hm) ht.symm
  intro k _ hz
  let q := ringChar k
  have hd (i : σ →₀ ℕ) : (q : ℤ) ∣ coeff i g := by
    rw [← CharP.intCast_eq_zero_iff k q,← over_coeff,hz,coeff_zero]
  have hq : q ≠ 0 := by
    intro hq
    have ht := hd m
    rw [hq,Nat.cast_zero,zero_dvd_iff] at ht
    exact hm' ht
  have hq1 : 1 < q := by
    have hne : q ≠ 1 := by
      intro hne
      have hz := CharP.cast_eq_zero k q
      rw [hne,Nat.cast_one] at hz
      exact one_ne_zero hz
    omega
  obtain ⟨v,hv,hu⟩ := divide g hq hd
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hu' : over ℚ v = C ((q : ℚ)⁻¹ * a) * f := by
    apply mul_left_cancel₀ (show (C (q : ℚ) : MvPolynomial σ ℚ) ≠ 0 from
      MvPolynomial.C_ne_zero.mpr hq')
    rw [← hu,he,← mul_assoc,← map_mul,mul_inv_cancel_left₀ hq']
  have hmin : Nat.find hex ≤ (coeff m v).natAbs :=
    Nat.find_min' hex ⟨v,_,mul_ne_zero (inv_ne_zero hq') ha,hu',rfl⟩
  apply (not_lt_of_ge hmin)
  rw [← hn,hv,Int.natAbs_mul,Int.natAbs_natCast]
  have ht : coeff m v ≠ 0 := by
    intro hx
    apply hm'
    rw [hv,hx,mul_zero]
  simpa using Nat.mul_lt_mul_of_pos_right hq1 (Int.natAbs_pos.mpr ht)

theorem Lift.support (h : Lift f g) (k : Type) [Field k] :
    (over k g).support ⊆ f.support := by
  intro m hm
  obtain ⟨a,_,he⟩ := h.line
  by_contra hn
  have ht := congrArg (coeff m) he
  rw [over_coeff,coeff_C_mul,notMem_support_iff.mp hn,mul_zero] at ht
  apply mem_support_iff.mp hm
  rw [over_coeff,Int.cast_eq_zero.mp ht,Int.cast_zero]

end Cost.Integral

end

/-!
The coefficient model is defined over the integers. A rational identity
on that model can be checked there and specialized in any characteristic.
-/
noncomputable section
namespace Cost.Integral
open WSlope WSlope.Global WSlope.Param MvPolynomial

variable {s d : ℕ} {σ : Type}
    {f : MvPolynomial σ ℚ} {g : MvPolynomial σ ℤ}

theorem Lift.degree (h : Lift f g) (k : Type) [Field k] (i : σ) :
    degreeOf i (over k g) ≤ degreeOf i f :=
  degreeOf_le_iff.mpr fun _ hm => monomial_le_degreeOf i (h.support k hm)

theorem Lift.graded (h : Lift f g) (k : Type) [Field k] {n : ℕ}
    (hf : f.IsHomogeneous n) : (over k g).IsHomogeneous n :=
  fun _ hm => hf (mem_support_iff.mp (h.support k (mem_support_iff.mpr hm)))

def modelZ (s d : ℕ) (i : Local s d) : MvPolynomial (Coord s d) ℤ :=
  coeff (box (Fin s) d i) (WSlope.Param.reduced X)

theorem over_model (k : Type) [Field k] (i : Local s d) :
    over k (modelZ s d i) = model s d k i := by
  unfold over modelZ model
  rw [← MvPolynomial.coeff_map,map_reduced]
  have he : (MvPolynomial.map (Int.castRingHom k)) ∘
      (X : Coord s d → MvPolynomial (Coord s d) ℤ) = X := by
    funext j
    simp
  rw [he]

theorem over_subst (k : Type) [Field k] (g : Test (Local s d) ℤ) :
    over k (eval₂Hom C (modelZ s d) g) = eval₂Hom C (model s d k) (over k g) := by
  unfold over
  rw [MvPolynomial.map_eval₂Hom,MvPolynomial.eval₂Hom_map_hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · ext z
    simp
  · exact funext (over_model k)

theorem model_transfer {f : Test (Local s d) ℚ} {g : Test (Local s d) ℤ}
    (hf : eval₂Hom C (model s d ℚ) f = 0) (h : Lift f g)
    (k : Type) [Field k] :
    eval₂Hom C (model s d k) (over k g) = 0 := by
  obtain ⟨a,_,ha⟩ := h.line
  have hz : eval₂Hom C (modelZ s d) g = 0 := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_zero]
    change over ℚ _ = 0
    rw [over_subst,ha,map_mul,hf,mul_zero]
  rw [← over_subst,hz,over,map_zero]

end Cost.Integral

end

/-!
A common integer coefficient array for all characteristics. Neither
the relations nor the degree bounds have to be fitted to the field.
-/
noncomputable section
namespace Cost.Integral
open WSlope WSlope.Global WSlope.Param WSlope.Raw MvPolynomial

variable {s d ℓ : ℕ}

/-- The class p = 0 covers characteristic zero and every sufficiently
large characteristic. Positive p selects the exact characteristic. -/
structure Family (s d ℓ : ℕ) where
  p : ℕ
  equations : Index ℓ (Local s d) → Test (Local s d) ℤ

instance : CoeFun (Family s d ℓ) (fun _ => Index ℓ (Local s d) → Test (Local s d) ℤ) :=
  ⟨Family.equations⟩

def specialize (k : Type) [Field k] (g : Family s d ℓ) := fun i => over k (g i)

theorem family (p : ℕ) {f : Index ℓ (Local s d) → Test (Local s d) ℚ}
    (hs : SparseFamily f ℓ) (hv : Vanishes (model s d ℚ) f)
    (hℓ : LowDegree f ℓ) (hg : Graded f) :
    ∃ g : Family s d ℓ, g.p = p ∧ ∀ (k : Type) [Field k],
      SparseFamily (specialize k g) ℓ ∧ Vanishes (model s d k) (specialize k g) ∧
      LowDegree (specialize k g) ℓ ∧ Graded (specialize k g) := by
  choose g h using fun i => primitive (hs.nonzero i)
  refine ⟨⟨p,g⟩,rfl,?_⟩
  intro k _
  refine ⟨⟨fun i => (h i).nonzero k,?_⟩,fun i => model_transfer (hv i) (h i) k,
    fun i _ hm => hℓ i _ ((h i).support k hm),?_⟩
  · intro t
    obtain ⟨a,ha,hz⟩ := hs.sparse t
    exact ⟨a,fun j => ((h a).degree k j).trans (ha j),
      fun j hj => Nat.eq_zero_of_le_zero (((h a).degree k j).trans (hz j hj).le)⟩
  · intro i
    obtain ⟨n,hn⟩ := hg i
    exact ⟨n,(h i).graded k hn⟩

theorem universal (d p : ℕ) :
    ∃ g : Family (Refined.labels d) (max 1 d) (2^Refined.labels d),
      g.p = p ∧ ∀ (k : Type) [Field k],
        SparseFamily (specialize k g) (2^Refined.labels d) ∧
        Vanishes (model (Refined.labels d) (max 1 d) k) (specialize k g) ∧
        LowDegree (specialize k g) (2^Refined.labels d) ∧ Graded (specialize k g) := by
  obtain ⟨f,hs,hv,hℓ,hg⟩ := Refined.homogeneous_family ℚ d
  exact family p hs hv hℓ hg

end Cost.Integral

end

/-! Integer internal-translation rows, prior to any support truncation. -/
noncomputable section
namespace Cost.Integral
open WSlope WSlope.Global WSlope.Param WSlope.Raw MvPolynomial
variable {σ μ : Type} [Fintype σ] {s d ℓ : ℕ}

abbrev PolyRows (σ μ : Type) := MvPolynomial μ (Test σ ℤ)

def symbolicZ (pos : σ ↪ (μ →₀ ℕ)) (f : Test σ ℤ) : PolyRows σ μ :=
  eval₂Hom (C.comp C : ℤ →+* PolyRows σ μ)
    (translateVec pos (X : μ → PolyRows σ μ) (C ∘ X)) f

theorem row_over (k : Type) [Field k] (pos : σ ↪ (μ →₀ ℕ)) (f : Test σ ℤ) :
    MvPolynomial.map (MvPolynomial.map (Int.castRingHom k)) (symbolicZ pos f) =
      symbolic pos (over k f) := by
  let ψ : PolyRows σ μ →+* Coeff σ μ k :=
    MvPolynomial.map (MvPolynomial.map (Int.castRingHom k))
  have hv : ψ ∘ (X : μ → PolyRows σ μ) = X := by funext j; simp [ψ]
  have hh : ψ ∘ (C ∘ X : σ → PolyRows σ μ) = C ∘ X := by funext j; simp [ψ]
  have he : ψ.comp (C.comp C) = embedded.comp (Int.castRingHom k) := Subsingleton.elim _ _
  have hm := map_translateVec (R := PolyRows σ μ) (S := Coeff σ μ k) ψ pos X (C ∘ X)
  rw [hv,hh] at hm
  change ψ _ = _
  unfold symbolicZ symbolic over
  rw [MvPolynomial.map_eval₂Hom,MvPolynomial.eval₂Hom_map_hom,he]
  exact MvPolynomial.eval₂Hom_congr rfl hm rfl

def rowZ (f : Family s d ℓ) (i : Index ℓ (Local s d)) (b : Fin s →₀ ℕ) :
    Test (Local s d) ℤ := coeff b (symbolicZ (box (Fin s) d) (f i))

end Cost.Integral

end

/-! One table of surviving terms for each exceptional characteristic
and a common one for all remaining fields. This is part of the fixed
program design. No tests of polynomial support are primitive. -/
noncomputable section
namespace Cost.Integral
open WSlope WSlope.Global WSlope.Param WSlope.Raw MvPolynomial
variable {σ : Type} {s d ℓ : ℕ} {k : Type} [Field k]

def limit (f : Test σ ℤ) := f.support.sup fun i => (coeff i f).natAbs

def large (k : Type) [Field k] (r : ℕ) := ringChar k = 0 ∨ r < ringChar k

theorem large.mono {r t : ℕ} (h : large k r) (ht : t ≤ r) : large k t :=
  h.imp_right (lt_of_le_of_lt ht)

theorem stable (f : Test σ ℤ) (h : large k (limit f)) :
    (over k f).support = f.support := by
  apply Finset.Subset.antisymm (MvPolynomial.support_map_subset _ _)
  intro i hi
  have hn := mem_support_iff.mp hi
  change i ∈ (over k f).support
  rw [mem_support_iff,over_coeff,ne_eq,CharP.intCast_eq_zero_iff k (ringChar k)]
  intro he
  rcases h with hz|hb
  · rw [hz,Nat.cast_zero,zero_dvd_iff] at he
    exact hn he
  · have hu := Int.natAbs_le_of_dvd_ne_zero he hn
    rw [Int.natAbs_natCast] at hu
    exact hb.not_ge (hu.trans (Finset.le_sup (f := fun i => (coeff i f).natAbs) hi))

open scoped Classical

def rowSupport (g : Family s d ℓ) (i : Index ℓ (Local s d)) (b : Fin s →₀ ℕ) :=
  (rowZ g i b).support.filter fun m => ¬ (g.p : ℤ) ∣ coeff m (rowZ g i b)

def surviving (g : Family s d ℓ) (i : Index ℓ (Local s d)) :=
  (symbolicZ (box (Fin s) d) (g i)).support.filter fun b => rowSupport g i b ≠ ∅

def coverage (g : Family s d ℓ) : Finset (Fin s →₀ ℕ) :=
  insert 0 (Finset.univ.biUnion fun i => surviving g i)

def threshold (g : Family s d ℓ) :=
  Finset.univ.sup fun i => (symbolicZ (box (Fin s) d) (g i)).support.sup
    fun b => limit (rowZ g i b)

def active (k : Type) [Field k] (g : Family s d ℓ) :=
  (g.p = 0 ∧ large k (threshold g)) ∨ ringChar k = g.p

theorem stable_row (g : Family s d ℓ) (h : active k g)
    (i : Index ℓ (Local s d)) (b : Fin s →₀ ℕ) :
    (over k (rowZ g i b)).support = rowSupport g i b := by
  rcases h with ⟨h0,h⟩|he
  · have eq : rowSupport g i b = (rowZ g i b).support := by
      ext m
      simp [rowSupport,h0,mem_support_iff]
    rw [eq]
    by_cases hb : b ∈ (symbolicZ (box (Fin s) d) (g i)).support
    · apply stable
      exact h.mono ((Finset.le_sup (f := fun b => limit (rowZ g i b)) hb).trans
        (Finset.le_sup (f := fun i => (symbolicZ (box (Fin s) d) (g i)).support.sup
          fun b => limit (rowZ g i b)) (Finset.mem_univ i)))
    · rw [show rowZ g i b = 0 from notMem_support_iff.mp hb,over,map_zero,support_zero,support_zero]
  · ext m
    rw [rowSupport,Finset.mem_filter,mem_support_iff,over_coeff,ne_eq,
      CharP.intCast_eq_zero_iff k (ringChar k),he,mem_support_iff]
    exact ⟨fun e => ⟨fun hz => e (hz.symm ▸ dvd_zero _),e⟩,And.right⟩

theorem stable_expansion (g : Family s d ℓ) (h : active k g)
    (i : Index ℓ (Local s d)) :
    (symbolic (box (Fin s) d) (specialize k g i)).support = surviving g i := by
  rw [specialize,← row_over]
  ext b
  have hs : b ∈ (MvPolynomial.map (MvPolynomial.map (Int.castRingHom k))
      (symbolicZ (box (Fin s) d) (g i))).support ↔ rowSupport g i b ≠ ∅ := by
    rw [mem_support_iff,MvPolynomial.coeff_map,← stable_row g h,ne_eq,ne_eq,support_eq_empty]
    rfl
  rw [surviving,Finset.mem_filter]
  exact ⟨fun hb => ⟨MvPolynomial.support_map_subset _ _ hb,hs.mp hb⟩,fun hh => hs.mpr hh.2⟩

theorem stable_cover (g : Family s d ℓ) (h : active k g) :
    cover (box (Fin s) d) (specialize k g) = coverage g := by
  unfold cover coverage
  simp_rw [stable_expansion g h]

end Cost.Integral

end

/-!
Use the integral internal cover as the literal address set.  The equality
with the support cover is used only in correctness proofs, never by an
operation changing the running program.
-/
noncomputable section
namespace Cost.Integral
open WSlope WSlope.Global WSlope.Param WSlope.Raw MvPolynomial
variable {s d ℓ P : ℕ} {k : Type} [Field k]

abbrev Address (g : Family s d ℓ) :=
  Index ℓ (Local s d) × {b // b ∈ coverage g}

def indexed (P : ℕ) (f : Index ℓ (Local s d) → Test (Local s d) k)
    (A : Finset (Fin s →₀ ℕ)) :
    System s d (Index ℓ (Local s d) × {b // b ∈ A}) k :=
  let t := extract (box (Fin s) d)
    (⟨Subtype.val,Subtype.val_injective⟩ : {b // b ∈ A} ↪ (Fin s →₀ ℕ)) f
  ⟨t,peers,testDegree t * P⟩

def uniform (P : ℕ) (g : Family s d ℓ) (k : Type) [Field k] :
    System s d (Address g) k :=
  indexed P (specialize k g) (coverage g)

theorem uniform_test (P : ℕ) (g : Family s d ℓ) (k : Type) [Field k] (i : Address g) :
    (uniform P g k).tests i = over k (rowZ g i.1 i.2.val) := by
  change coeff i.2.val (symbolic (box (Fin s) d) (over k (g i.1))) = _
  rw [← row_over,MvPolynomial.coeff_map]
  rfl

def weight (g : Family s d ℓ) :=
  Finset.univ.sup fun i : Address g => (rowSupport g i.1 i.2.val).sup mass

theorem uniform_degree (P : ℕ) (g : Family s d ℓ) (h : active k g) :
    testDegree (uniform P g k).tests = weight g := by
  unfold testDegree weight
  exact Finset.sup_congr rfl fun i _ => by
    rw [uniform_test,stable_row g h _ _]

theorem uniform_bound (P : ℕ) (g : Family s d ℓ) (h : active k g) :
    (uniform P g k).bound = weight g * P :=
  congrArg (· * P) (uniform_degree P g h)

theorem canonical_degree (g : Family s d ℓ) (h : active k g) :
    testDegree (boxTests (specialize k g)) = weight g := by
  have he := uniform_degree 1 g h
  unfold Address at he
  rw [uniform,← stable_cover g h] at he
  exact he

theorem card_address (g : Family s d ℓ) (h : active k g) :
    Fintype.card (Index ℓ (Local s d) × Internal (specialize k g)) =
      Fintype.card (Address g) := by
  unfold Address
  rw [← stable_cover g h]

theorem cert_iff {n : ℕ} (g : Family s d ℓ) (h : active k g)
    {A : Full P d (Fin n) k} :
    Certified (uniform P g k) A ↔ Certified (canonical P (specialize k g)) A := by
  unfold Address
  rw [uniform,← stable_cover g h]
  rfl

end Cost.Integral

end
