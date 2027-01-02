import SEDC.Graph
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Adding isolated vertices

The search may require a lower bound on the dimension. Extending a
permutation by fixed points preserves sign and support size. Conversely,
every allowed permutation of a padded graph fixes all new vertices.
Clipping the answer restores the original sentinel.
-/

set_option autoImplicit false

namespace SEDC
open Equiv Equiv.Perm

variable {n m : ℕ} {G : Graph n} {σ : Perm (Fin n)} {τ : Perm (Fin m)}

/-- Preserve the leading block and fill the additional rows and columns
with zeros. The applications below all have n ≤ m. -/
def padGraph (G : Graph n) (m : ℕ) : Graph m :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then G ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else false

@[simp] theorem padGraph_castLE (G : Graph n) (h : n ≤ m) (i j : Fin n) :
    padGraph G m (Fin.castLE h i) (Fin.castLE h j) = G i j := by
  simp [padGraph]

theorem padGraph_bounds {i j : Fin m} (he : padGraph G m i j = true) :
    i.val < n ∧ j.val < n := by
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · exact ⟨hi, hj⟩
    · simp [padGraph, hi, hj] at he
  · simp [padGraph, hi] at he

theorem extend_apply_castLE (h : n ≤ m) (σ : Perm (Fin n)) (i : Fin n) :
    σ.extendDomain (Fin.castLEquiv h) (Fin.castLE h i) = Fin.castLE h (σ i) :=
  extendDomain_apply_image σ (Fin.castLEquiv h) i

theorem allowed_padGraph_iff (h : n ≤ m) :
    Allowed (padGraph G m) (σ.extendDomain (Fin.castLEquiv h)) ↔ Allowed G σ := by
  constructor
  · intro ha i hi
    have hm : σ.extendDomain (Fin.castLEquiv h) (Fin.castLE h i) ≠ Fin.castLE h i := by
      rw [extend_apply_castLE]
      exact fun he => hi (Fin.ext (congrArg (fun z : Fin m => z.val) he))
    have he := ha _ hm
    rwa [extend_apply_castLE, padGraph_castLE] at he
  · intro ha i hi
    have bi : i.val < n := by
      by_contra hb
      exact hi (extendDomain_apply_not_subtype σ (Fin.castLEquiv h) hb)
    let j : Fin n := ⟨i.val, bi⟩
    change σ.extendDomain (Fin.castLEquiv h) (Fin.castLE h j) ≠ Fin.castLE h j at hi
    change padGraph G m (Fin.castLE h j)
      (σ.extendDomain (Fin.castLEquiv h) (Fin.castLE h j)) = true
    rw [extend_apply_castLE] at hi
    rw [extend_apply_castLE, padGraph_castLE]
    exact ha j (fun hf => hi (congrArg (Fin.castLE h) hf))

theorem oddTerm_padGraph_iff (h : n ≤ m) :
    OddTerm (padGraph G m) (σ.extendDomain (Fin.castLEquiv h)) ↔ OddTerm G σ := by
  rw [OddTerm, OddTerm, sign_extendDomain, allowed_padGraph_iff h]

theorem Allowed.exists_extension (h : n ≤ m) (ha : Allowed (padGraph G m) τ) :
    ∃ σ : Perm (Fin n), σ.extendDomain (Fin.castLEquiv h) = τ := by
  have hfix (i : Fin m) (hi : τ i ≠ i) : i.val < n ∧ (τ i).val < n :=
    padGraph_bounds (ha i hi)
  have hstable (i : Fin m) : (τ i).val < n ↔ i.val < n := by
    by_cases hi : τ i = i
    · rw [hi]
    · exact iff_of_true (hfix i hi).2 (hfix i hi).1
  let ρ := τ.subtypePerm (p := fun i => i.val < n) hstable
  obtain ⟨σ, he⟩ := (Fin.castLEquiv h).permCongr.surjective ρ
  refine ⟨σ, Equiv.ext fun i => ?_⟩
  by_cases hi : i.val < n
  · rw [extendDomain_apply_subtype σ (Fin.castLEquiv h) hi]
    exact congrArg (fun f : Perm {j : Fin m // j.val < n} => (f ⟨i, hi⟩).val) he
  · rw [extendDomain_apply_not_subtype σ (Fin.castLEquiv h) hi]
    by_contra hne
    exact hi (hfix i (Ne.symm hne)).1

theorem shortestLength_padGraph (G : Graph n) (h : n ≤ m) :
    shortestLength G = min (n + 1) (shortestLength (padGraph G m)) := by
  apply le_antisymm
  · refine le_min (shortestLength_le_sentinel G) ?_
    rcases (shortestLength_le_sentinel (padGraph G m)).eq_or_lt with he | he
    · rw [he]
      exact (shortestLength_le_sentinel G).trans (Nat.succ_le_succ h)
    obtain ⟨τ, hc, hcard⟩ := exists_shortestCycle he
    obtain ⟨σ, hext⟩ := hc.2.2.exists_extension h
    rw [← hext] at hc hcard
    rw [card_support_extend_domain] at hcard
    exact (shortestLength_le_oddTerm ((oddTerm_padGraph_iff h).mp hc.oddTerm)).trans hcard.le
  · rcases (shortestLength_le_sentinel G).eq_or_lt with he | he
    · rw [he]
      exact min_le_left _ _
    obtain ⟨σ, hc, hcard⟩ := exists_shortestCycle he
    have hle := shortestLength_le_oddTerm ((oddTerm_padGraph_iff h).mpr hc.oddTerm)
    rw [card_support_extend_domain, hcard] at hle
    exact (min_le_right _ _).trans hle

end SEDC
