module

public import Delta.Counting

/-! Root success. The witness U and the release order occur only in this proof. -/
@[expose] public section

namespace Delta
open Polynomial Mode Function Finset
noncomputable section

variable {E K Ω : Type*} [DecidableEq E] [Fintype E] [Field K]

theorem disc_stable {a b c : K[X]} {r : ℕ} (hd : b^2 = 4*a*c)
    (ha : ord a = ↑r) (hc : ↑r < ord c) (t : K) :
    ord (a + b*C t + c*(C t)^2) = ↑r := by
  have hb := disc_low hd ha.ge hc.le
  have h := disc_coeff hd ha.ge hc.le
  have hz := coeff_eq_zero_of_lt_trailingDegree hc
  rw [hz, mul_zero, sq_eq_zero_iff] at h
  apply (coeff_at (low_add (low_add ha.ge (low_right hb _)) (low_right hc.le _))).mp
  rw [coeff_add, coeff_add, coeff_mul_C, ← C_pow, coeff_mul_C, h, hz]
  simpa using (coeff_at ha.ge).mpr ha

def release (U S : Finset E) (i : E) := if i ∈ S then free else done U i

def labels (S : Finset E) (α : E → K) (i : E) := if i ∈ S then α i else 1

omit [Fintype E] in
theorem release_insert (U S : Finset E) (e : E) :
    release U (insert e S) = update (release U S) e free := by
  funext i
  by_cases hi : i = e <;> simp [hi, release]

omit [Fintype E] in
theorem labels_insert (S : Finset E) (α : E → K) (e : E) :
    labels (insert e S) α = update (labels S α) e (α e) := by
  funext i
  by_cases hi : i = e <;> simp [hi, labels]

namespace Input

variable (I : Input E K)

theorem start {U : Finset E} (hu : I.MinLoss U) (hmin : ∀ V, V ⊂ U → ¬I.MinLoss V)
    (α : E → K) {S : Finset E} (hs : S ⊆ U) :
    I.ψ (labels S α) (release U S) = ↑(2 * I.loss U) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : release U ∅ = done U := by ext; simp [release]
    rw [he]
    exact I.end_ord ((I.end_ne_zero U _).mpr ⟨hu.1, by simp [labels]⟩)
  | @insert e S he ih =>
    obtain ⟨heu, hsu⟩ := insert_subset_iff.mp hs
    specialize ih hsu
    let σ := release U S
    let β := labels S α
    have ha : update σ e keep = σ :=
      (show keep = σ e by simp [σ, release, he, done, heu]) ▸ update_eq_self _ _
    have hb : update β e 1 = β := by
      have h : β e = 1 := by simp [β, labels, he]
      rw [← h, update_eq_self]
    have no : ∀ V, Extends (update σ e drop) V → ¬I.MinLoss V := by
      intro V hv
      apply hmin
      have hvu : V ⊆ U := by
        intro i hi
        by_contra hiu
        have hin : i ∉ S := fun h => hiu (hsu h)
        have hie : i ≠ e := fun eq => hiu (eq ▸ heu)
        have hdrop : update σ e drop i = drop := by
          simp [σ, release, hin, hie, hiu, done]
        have h' := hv i (by rw [hdrop]; decide)
        simp [hdrop, done, hi] at h'
      apply (ssubset_iff_of_subset hvu).mpr
      refine ⟨e, heu, ?_⟩
      intro hiv
      have h' := hv e (by simp)
      simp [done, hiv] at h'
    obtain ⟨b, hd, h⟩ := I.formula β σ e
    have hc := I.strict hu no (update β e 1)
    have hd' : ord (I.D (update β e 1) (update σ e keep)) = ↑(2 * I.loss U) := by
      rw [ha, hb]; exact ih
    rw [labels_insert, release_insert, ψ, (h (α e)).2.2]
    exact disc_stable hd hd' hc _

theorem release_one {U S : Finset E} (hu : I.MinLoss U) {e : E}
    (he : e ∉ S) (heu : e ∉ U) (f : Ω → K) (hf : Injective f)
    (x : E → Ω) (hx : I.ψ (labels S (f ∘ x)) (release U S) = ↑(2 * I.loss U))
    (u v : Ω)
    (bu : I.ψ (labels (insert e S) (f ∘ update x e u)) (release U (insert e S)) ≠ ↑(2 * I.loss U))
    (bv : I.ψ (labels (insert e S) (f ∘ update x e v)) (release U (insert e S)) ≠ ↑(2 * I.loss U)) :
    u = v := by
  let σ := release U S
  let β := labels S (f ∘ x)
  have hs : update σ e drop = σ := by
    have h : σ e = drop := by simp [σ, release, he, done, heu]
    rw [← h, update_eq_self]
  have hb : update β e 1 = β := by
    have h : β e = 1 := by simp [β, labels, he]
    rw [← h, update_eq_self]
  have lab (a : Ω) : labels (insert e S) (f ∘ update x e a) = update β e (f a) := by
    ext i
    by_cases hi : i = e <;> simp [hi, labels, β]
  obtain ⟨b, hd, h⟩ := I.formula β σ e
  have hc : ord (I.D (update β e 1) (update σ e drop)) = ↑(2 * I.loss U) := by
    rw [hs, hb]; exact hx
  rw [ψ, lab, release_insert, (h (f u)).2.2] at bu
  rw [ψ, lab, release_insert, (h (f v)).2.2] at bv
  exact hf (bad_unique hd (I.lower hu _ _) hc.ge (.inr hc) bu bv)

variable [Fintype Ω]

/-- The stronger Q^k (Q-1)^(N-k) bound, including zero weights. -/
theorem root_count {U : Finset E} (hu : I.MinLoss U) (hm : ∀ V, V ⊂ U → ¬I.MinLoss V)
    (f : Ω → K) (hf : Injective f) (hQ : 0 < Fintype.card Ω) :
    Fintype.card Ω ^ U.card * (Fintype.card Ω - 1)^(Fintype.card E - U.card) ≤
    count (fun x : E → Ω => I.ψ (f ∘ x) star = ↑(2 * I.loss U)) := by
  let p := fun B (x : E → Ω) =>
    I.ψ (labels (U ∪ B) (f ∘ x)) (release U (U ∪ B)) = ↑(2 * I.loss U)
  have hi : ∀ x, p ∅ x := by
    intro x
    unfold p
    rw [union_empty]
    exact I.start hu hm _ (Subset.refl _)
  have h : ∀ S ⊆ Uᶜ, ∀ e ∈ Uᶜ, e ∉ S → ∀ x, p S x →
      ∀ u v, ¬p (insert e S) (update x e u) → ¬p (insert e S) (update x e v) → u = v := by
    intro S _ e heu he x hx
    have hen := mem_compl.mp heu
    have hes : e ∉ U ∪ S := by simp [hen, he]
    unfold p
    rw [union_insert]
    exact I.release_one hu hes hen f hf x hx
  have hh := count_iterate _ _ hQ hi h
  have he : Fintype.card E - (Fintype.card E - U.card) = U.card := by
    have := card_le_univ U
    omega
  have eq : p Uᶜ = (fun x : E → Ω => I.ψ (f ∘ x) star = ↑(2 * I.loss U)) := by
    funext x
    simp only [p, union_compl]
    have ha : labels univ (f ∘ x) = f ∘ x := by ext; simp [labels]
    have hs : release U univ = star := by ext; simp [release, star]
    rw [ha, hs]
  rwa [eq, card_compl, he] at hh

end Input
end
end Delta
