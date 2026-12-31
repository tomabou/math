import Rank2.Pencil

/-! A deletion-minimal mask is exactly the support of an actual monomial,
including in small characteristic and in the zero-rank case. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil
open MvPolynomial
variable {n p m r : ℕ} {K : Type} [Field K]

def Optimal (a : Data n p m K) (s : Support m) : Prop :=
  rank a s = rank a (Support.all m) ∧
  ∀ i, s i = true → rank a (Support.drop s i) < rank a (Support.all m)

theorem Optimal.minimal {a : Data n p m K} {s : Support m} (hs : Optimal a s)
    {t : Support m} (ht : t ≤ s) (he : rank a t = rank a (Support.all m)) : t = s := by
  funext i
  by_cases hi : s i = true
  · rw [hi]
    by_contra bad
    have hl : t ≤ Support.drop s i := by
      intro j
      by_cases hj : j = i
      · simp [hj, Bool.eq_false_iff.mpr bad]
      · simpa [Support.drop, hj] using ht j
    exact (hs.2 i hi).not_ge (he.ge.trans (rank_mono a hl))
  · have : t i ≠ true := fun h => hi (Support.of_true ht h)
    rw [Bool.eq_false_iff.mpr this, Bool.eq_false_iff.mpr hi]

abbrev Degree (m : ℕ) := Fin m →₀ ℕ

def Allowed (s : Support m) (d : Degree m) : Prop :=
  ∀ i ∈ d.support, s i = true

theorem erase_monomial (s : Support m) (d : Degree m) (a : K) :
    (Allowed s d → eraseVars s (monomial d a) = monomial d a) ∧
    (¬Allowed s d → eraseVars s (monomial d a) = 0) := by
  unfold eraseVars
  rw [eval₂Hom_monomial]
  constructor
  · intro h
    rw [monomial_eq]
    congr 1
    unfold Finsupp.prod
    exact Finset.prod_congr rfl fun i hi => by simp [h i hi]
  · intro h
    unfold Allowed at h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    unfold Finsupp.prod
    rw [Finset.prod_eq_zero hi, mul_zero]
    simp [hn, zero_pow (Finsupp.mem_support_iff.mp hi)]

theorem coeff_erase (s : Support m) (d : Degree m) (P : Pol m K) :
    (Allowed s d → (eraseVars s P).coeff d = P.coeff d) ∧
    (¬Allowed s d → (eraseVars s P).coeff d = 0) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e a =>
    by_cases he : Allowed s e
    · rw [(erase_monomial s e a).1 he]
      exact ⟨fun _ => rfl, fun hd => by
        rw [coeff_monomial, ite_eq_right (show e ≠ d from fun eq => hd (eq ▸ he))]⟩
    · simp only [(erase_monomial s e a).2 he, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact ⟨fun hd => by
        rw [coeff_monomial, ite_eq_right (show e ≠ d from fun eq => he (eq.symm ▸ hd))],
        fun _ => trivial⟩
  | add P Q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact ⟨fun h => by rw [hp.1 h, hq.1 h], fun h => by rw [hp.2 h, hq.2 h, add_zero]⟩

def minor (a : Data n p m K) (s : Support m) (I : Fin r → Fin n) (J : Fin r → Fin p) :
    Pol m K := ((symbolic a s).submatrix I J).det

theorem erase_minor (a : Data n p m K) {s t : Support m} (h : s ≤ t)
    (I : Fin r → Fin n) (J : Fin r → Fin p) :
    eraseVars s (minor a t I J) = minor a s I J := by
  unfold minor
  rw [RingHom.map_det]
  change (((symbolic a t).map (eraseVars s)).submatrix I J).det = _
  rw [symbolic_erase a h]

theorem coeff_minor_ne (a : Data n p m K) {s t : Support m} (h : s ≤ t)
    (I : Fin r → Fin n) (J : Fin r → Fin p) (d : Degree m) :
    (minor a s I J).coeff d ≠ 0 ↔ Allowed s d ∧ (minor a t I J).coeff d ≠ 0 := by
  rw [← erase_minor a h]
  have hm := coeff_erase s d (minor a t I J)
  by_cases hs : Allowed s d
  · simp [hs, hm.1 hs]
  · simp [hs, hm.2 hs]

theorem ne_of_coeff {P : Pol m K} {d : Degree m} (h : P.coeff d ≠ 0) : P ≠ 0 :=
  fun he => h (by simp [he])

theorem exists_coeff {P : Pol m K} (h : P ≠ 0) : ∃ d : Degree m, P.coeff d ≠ 0 := by
  by_contra! hn
  exact h (MvPolynomial.ext _ _ fun d => by simp [hn d])


def Witness (a : Data n p m K) (r : ℕ) (s : Support m) : Prop :=
  ∃ (I : Fin r → Fin n) (J : Fin r → Fin p) (d : Degree m),
    (minor a (Support.all m) I J).coeff d ≠ 0 ∧
    ∀ i, i ∈ d.support ↔ s i = true

theorem Optimal.exact {a : Data n p m K} {s : Support m} (hs : Optimal a s)
    {I : Fin (rank a s) → Fin n} {J : Fin (rank a s) → Fin p} {d : Degree m}
    (h : (minor a s I J).coeff d ≠ 0) :
    (minor a (Support.all m) I J).coeff d ≠ 0 ∧
    ∀ i, i ∈ d.support ↔ s i = true := by
  obtain ⟨ha, hn⟩ := (coeff_minor_ne a (Support.le_all s) I J d).mp h
  refine ⟨hn, fun i => ⟨ha i, fun hi => ?_⟩⟩
  by_contra hni
  have hd : Allowed (Support.drop s i) d := by
    intro j hj
    have hji : j ≠ i := fun e => hni (e ▸ hj)
    simpa [Support.drop, hji] using ha j hj
  have he := (coeff_minor_ne a (Support.drop_le s i) I J d).mpr ⟨hd, h⟩
  have hu : rank a s ≤ rank a (Support.drop s i) :=
    minor_le_fracRank (A := symbolic a (Support.drop s i)) (i := I) (j := J) (ne_of_coeff he)
  exact (hs.2 i hi).not_ge (hs.1.ge.trans hu)

theorem Optimal.witness {a : Data n p m K} {s : Support m} (hs : Optimal a s) :
    Witness a (rank a (Support.all m)) s := by
  rw [← hs.1]
  obtain ⟨I,J,hIJ⟩ := fracRank_minor (symbolic a s)
  obtain ⟨d, hd⟩ := exists_coeff hIJ
  exact ⟨I, J, d, hs.exact (I := I) (J := J) hd⟩

end Rank2.Pencil
