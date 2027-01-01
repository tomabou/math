import FastLDMI.Integer

/-!
# Boundary families for the principal-minor specification

These statements concern every legal result, including all maximum-weight
ties. They use direct determinant calculations with the same twists and
private witnesses as the public problem.
-/

open LDMI Finset
open scoped symmDiff
namespace FastLDMI.Boundary
variable {K α : Type} [Field K] [DecidableEq α] {n x y : ℕ}

def diag (K α : Type) [Field K] [DecidableEq α] : Mat α K :=
  fun i j => if i = j then 1 else 0

theorem diag_skew (two : (1 : K) + 1 = 0) : Skew (diag K α) := by
  intro i j
  by_cases e : i = j
  · subst j
    simpa [diag] using (eq_neg_iff_add_eq_zero.mpr two)
  simp [diag,e,Ne.symm e]

theorem diag_principal (s : Finset α) :
    (principal (diag K α) s).det = 1 := by
  have h : principal (diag K α) s = 1 := by
    ext i j
    simp only [principal,Matrix.of_apply,diag,Matrix.one_apply,Subtype.val_inj]
  rw [h,Matrix.det_one]

theorem zero_principal (s : Finset α) :
    (principal (fun _ _ => (0:K)) s).det ≠ 0 ↔ s = ∅ := by
  constructor
  · intro h
    by_contra e
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr e
    letI : Nonempty (↥s) := ⟨⟨a,ha⟩⟩
    apply h
    change (0 : Matrix (↥s) (↥s) K).det = 0
    exact Matrix.det_zero inferInstance
  · rintro rfl
    simp

def free (K : Type) [Field K] (l : Finset (Fin n ⊕ Fin x))
    (r : Finset (Fin n ⊕ Fin y)) (w : Fin n → ℤ) : IntegerInput n x y K :=
  ⟨diag K _,l,diag K _,r,w⟩

def forced (K : Type) [Field K] (l : Finset (Fin n ⊕ Fin x))
    (r : Finset (Fin n ⊕ Fin y)) (w : Fin n → ℤ) : IntegerInput n x y K :=
  ⟨fun _ _ => 0,l,fun _ _ => 0,r,w⟩

variable {l : Finset (Fin n ⊕ Fin x)} {r : Finset (Fin n ⊕ Fin y)}
    {w : Fin n → ℤ} {o : LDMI.Result n x y}

theorem free_input (two : (1 : K) + 1 = 0) : IsSkew (free K l r w) :=
  ⟨diag_skew two,diag_skew two⟩

theorem forced_input : IsSkew (forced K l r w) :=
  ⟨fun _ _ => (neg_zero).symm,fun _ _ => (neg_zero).symm⟩

theorem free_common (b : Witness n x y) : Common (free K l r w) b := by
  simp [Common,free,diag_principal]

theorem forced_common (b : Witness n x y) :
    Common (forced K l r w) b ↔ b.1.disjSum b.2.1 = l ∧ b.1.disjSum b.2.2 = r := by
  simp only [Common,forced,zero_principal,symmDiff_eq_empty]

/-- The zero matrix forces the public twist and each private twist.
The two public parts may disagree. -/
theorem forced_result (h : IntegerSpec (forced K l r w) o) :
    o = if l.toLeft = r.toLeft then some (l.toLeft,l.toRight,r.toRight) else none := by
  cases o with
  | none =>
    split
    · rename_i e
      apply False.elim
      apply h
      refine ⟨(l.toLeft,l.toRight,r.toRight), (forced_common _).mpr ?_⟩
      simp only
      exact ⟨toLeft_disjSum_toRight,by rw [e,toLeft_disjSum_toRight]⟩
    · rfl
  | some p =>
    obtain ⟨a,b⟩ := (forced_common _).mp h.1
    subst l
    subst r
    simp

/-- Nonzero diagonal in characteristic two. Every public set is
available, including the empty set and every subset of zero-weight
indices. The chosen set must include positives and omit negatives. -/
theorem free_result (h : IntegerSpec (free K l r w) o) :
    ∃ p, o = some p ∧
      (∀ i, 0 < w i → i ∈ p.1) ∧ (∀ i, w i < 0 → i ∉ p.1) := by
  cases o with
  | none => exact False.elim (h ⟨(∅,∅,∅),free_common _⟩)
  | some p =>
    refine ⟨p,rfl,?_,?_⟩
    · intro i hi
      by_contra hn
      have k := h.2 (insert i p.1,p.2) (free_common _)
      simp only [reward,free,sum_insert hn] at k
      omega
    · intro i hi hin
      have k := h.2 (p.1.erase i,p.2) (free_common _)
      simp only [reward,free] at k
      have m := add_sum_erase p.1 w hin
      omega

theorem empty {J : IntegerInput 0 0 0 K} {v : LDMI.Result 0 0 0}
    (h : IntegerSpec J v) : v = some (∅,∅,∅) := by
  cases v with
  | some p => exact congrArg some (Subsingleton.elim _ _)
  | none =>
    apply False.elim
    apply h
    refine ⟨(∅,∅,∅),?_⟩
    have a : J.tl = ∅ := Subsingleton.elim _ _
    have b : J.tr = ∅ := Subsingleton.elim _ _
    simp [Common,a,b]

end FastLDMI.Boundary

