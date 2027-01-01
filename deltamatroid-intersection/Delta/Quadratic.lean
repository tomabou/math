module

public import Delta.Pair

/-! The quadratic with zero discriminant attached to one undecided pair. -/
@[expose] public section

namespace Delta
open Matrix Sum Function Mode
noncomputable section

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem four_entries (a b c d w x y z : R)
    (h₁ : a*w + c*y + (w*a + y*c) = 0)
    (h₃ : a*x + c*z + (w*b + y*d) = 0) :
    (b*w-a*x+y*d-z*c)^2 = 4*(a*d-b*c)*(w*z-x*y) := by
  linear_combination (a*x+c*z+(w*b+y*d))*h₃ - (b*x+d*z+(x*b+z*d))*h₁

private theorem clear_scalar (q : R → R → R) (D A B C : R) (hne : D ≠ 0)
    (hd : B^2 = 4*A*C)
    (h : ∀ u v, q u v * D = A*u^2 + B*u*v + C*v^2) :
    ∃ b, b^2 = 4 * q 1 0 * q 0 1 ∧
      ∀ u v, q u v = q 1 0 * u^2 + b*u*v + q 0 1 * v^2 := by
  have ha : q 1 0 * D = A := by simpa using h 1 0
  have hc : q 0 1 * D = C := by simpa using h 0 1
  let b := q 1 1 - q 1 0 - q 0 1
  have hb : b*D = B := by
    unfold b
    rw [sub_mul, sub_mul, ha, hc, h]
    ring
  refine ⟨b, ?_, fun u v => ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hne)
    rw [← mul_pow, hb, hd, ← ha, ← hc]
    ring
  · apply mul_right_cancel₀ hne
    rw [h, ← ha, ← hb, ← hc]
    ring

/-- Homogeneous form also covers the all-zero pencil without any regularity hypothesis. -/
theorem Iso.quadratic {U V : Matrix (Pair E) (Pair E) R} (h : Iso U V) (e : E)
    (s t : E → R) :
    let q := fun u v => (combine U V (update s e u) (update t e v)).det
    ∃ b, b^2 = 4 * q 1 0 * q 0 1 ∧
      ∀ u v, q u v = q 1 0 * u^2 + b*u*v + q 0 1 * v^2 := by
  let M := fun u v => combine U V (update s e u) (update t e v)
  by_cases hx : ∃ u v, (M u v).det ≠ 0
  · obtain ⟨u₀,v₀,hp⟩ := hx
    let P := M u₀ v₀
    let K := P.adjugate
    let A := U*K
    let B := V*K
    have f := h.focus (update s e u₀) (update t e v₀) hp e
    have hd := four_entries (A (inl e) (inl e)) (A (inl e) (inr e))
      (A (inr e) (inl e)) (A (inr e) (inr e))
      (B (inl e) (inl e)) (B (inl e) (inr e))
      (B (inr e) (inl e)) (B (inr e) (inr e))
      (f (inl e) (inl e) rfl rfl) (f (inl e) (inr e) rfl rfl)
    apply clear_scalar (fun u v => (M u v).det) P.det _ _ _ hp hd
    intro u v
    have he : ∀ l, l ≠ inl e → l ≠ inr e → ∀ k, M u v l k = P l k := by
      rintro (i|i) hi hj k
      · have hi : i ≠ e := fun h => hi (congrArg inl h)
        simp only [P, M, combine_inl, update_of_ne hi]
      · have hj : i ≠ e := fun h => hj (congrArg inr h)
        simp only [P, M, combine_inr, update_of_ne hj]
    change (M u v).det * P.det = _
    rw [det_two_rows P _ (show (inl e : Pair E) ≠ inr e by simp) hp he]
    have eq : M u v * P.adjugate = combine A B (update s e u) (update t e v) :=
      combine_mul _ _ _ _ _
    rw [eq]
    simp only [combine_inl, combine_inr, update_self]
    ring
  · push Not at hx
    refine ⟨0, ?_, ?_⟩ <;> simp [M] at hx <;> simp [hx]

variable {K : Type*} [Field K]
open Polynomial

/-- Constant, quadratic and mixed terms in the variable label at e. -/
theorem Iso.choice {U V : Matrix (Pair E) (Pair E) K[X]} (h : Iso U V) (e : E)
    (σ : E → Mode) (α : E → K) (ρ : E → ℕ) :
    let D := fun m (t : K) => (pick U (cross V fun j => X ^ ρ j * C (update α e t j))
        (update σ e m)).det
    let a := D keep 1
    let c := D drop 1
    ∃ b, b^2 = 4*a*c ∧ ∀ t, D keep t = a ∧ D drop t = c*(C t)^2 ∧
      D free t = a + b*C t + c*(C t)^2 := by
  let s : E → K[X] := leftWeight σ
  let d : E → K[X] := rightWeight σ fun j => X ^ ρ j * C (α j)
  let q := fun u v => (combine U V (update s e u) (update d e v)).det
  let D := fun m (t : K) => (pick U (cross V fun j => X ^ ρ j * C (update α e t j))
        (update σ e m)).det
  have rep (m : Mode) (t : K) : D m t =
      q (if m = drop then 0 else 1) (if m = keep then 0 else X ^ ρ e * C t) := by
    unfold D q
    rw [pick_eq_combine]
    congr 2
    · ext1 j
      by_cases hj : j = e
      · subst j; simp [leftWeight]
      · simp [s, leftWeight, update_of_ne hj]
    · ext1 j
      by_cases hj : j = e
      · subst j; simp [rightWeight]
      · simp [d, rightWeight, update_of_ne hj]
  obtain ⟨b, hb, hq⟩ := h.quadratic e s d
  change ∀ u v, q u v = q 1 0 * u^2 + b*u*v + q 0 1 * v^2 at hq
  change b^2 = 4 * q 1 0 * q 0 1 at hb
  have hk (t) : D keep t = q 1 0 := by simp [rep]
  have ho (t) : D drop t = q 0 1 * (X ^ ρ e * C t)^2 := by
    rw [rep, hq]; simp
  change ∃ b, b^2 = 4 * D keep 1 * D drop 1 ∧ ∀ t, D keep t = D keep 1 ∧
      D drop t = D drop 1 * (C t)^2 ∧ D free t = D keep 1 + b*C t + D drop 1 * (C t)^2
  refine ⟨b * X ^ ρ e, ?_, fun t => ⟨(hk t).trans (hk 1).symm, ?_, ?_⟩⟩
  · rw [mul_pow, hb, hk, ho, map_one, mul_one]; ring
  · rw [ho, ho, map_one, mul_one]; ring
  · rw [rep free, hq, hk, ho]
    simp only [reduceCtorEq, ↓reduceIte, map_one]
    ring

end
end Delta
