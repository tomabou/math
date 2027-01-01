import FastLDMI.Tier.Sectional.Product

/-! # Restriction to any enumeration of a component -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r q' r' p s : I → ℤ} {l : ℤ}

variable [Fintype J] {e : J → I} {j₀ k₀ : J}


theorem span_sum (s : Span C e) (f : I → K) (w : ∀ i, ¬C i → f i = 0) :
    (∑ j, f (e j)) = ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ univ.filter C, f i := by
      apply sum_bij (fun j _ => e j)
      · exact fun j _ => mem_filter.mpr ⟨mem_univ _,s.mem j⟩
      · exact fun _ _ _ _ h => s.inj h
      · intro i u
        obtain ⟨j,d⟩ := s.fill _ (mem_filter.mp u).2
        exact ⟨j,mem_univ _,d⟩
      exact fun _ _ => rfl
    _ = ∑ i, f i := by
      apply sum_subset (filter_subset ..)
      intro i g h
      exact w i fun u => h (mem_filter.mpr ⟨g,u⟩)

theorem restrict_mul (s : Span C e) (z : Split C C X) (Y : Matrix I I K) :
    (X*Y).submatrix e e = X.submatrix e e * Y.submatrix e e := by
  ext i j
  symm
  apply span_sum s (fun k => X (e i) k * Y k (e j))
  intro k p
  rw [z.left (s.mem i) p,zero_mul]

theorem restrict_one (s : Span C e) :
    (1 : Matrix I I K).submatrix e e = 1 := by
  ext i j; simp [one_apply,s.inj.eq_iff]

theorem restrict_unit (s : Span C e) (z : Split C C X) (u : IsUnit X.det) :
    IsUnit (X.submatrix e e).det := by
  have t : X.submatrix e e * (X⁻¹).submatrix e e = 1 := by
    rw [← restrict_mul s z,mul_nonsing_inv _ u,restrict_one s]
  have w := congrArg Matrix.det t
  rw [det_mul,det_one] at w
  exact IsUnit.of_mul_eq_one _ w

theorem span_lift (s : Span C e) : Span (lift C) (both e) := by
  have h := both_span s
  have w : lift C = C ∘ slot := by ext i; cases i <;> rfl
  rw [w]; exact h

theorem block_mul (s : Span C e) (z : Split (lift C) (lift C) F) (G : Polar.Change I K) :
    block e (F*G) = block e F * block e G :=
  restrict_mul (span_lift s) z _

theorem split_energy (C : I → Prop) : Split (lift C) (lift C) (Polar.E I K) := by
  rintro (i|i) (j|j) n <;> first | exact (n rfl).elim | exact one_split C n

theorem block_energy (s : Span C e) : block e (Polar.E I K) = Polar.E J K := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact congrFun (congrFun (restrict_one (K:=K) s) _) _

theorem block_iso (s : Span C e) (z : Split (lift C) (lift C) F) (u : Iso F) :
    Iso (block e F) := by
  refine ⟨restrict_unit (span_lift s) z u.unit,?_⟩
  rw [energy_iff]
  have y := (energy_iff _).mp u.energy
  have h : block e (Fᵀ * Polar.E I K * F - Polar.E I K) =
      (block e F)ᵀ * Polar.E J K * block e F - Polar.E J K := by
    change block e (Fᵀ * Polar.E I K * F) - block e (Polar.E I K) = _
    rw [block_mul s (z.symm.mul (split_energy _)),block_mul s z.symm,block_energy s]
    rfl
  rw [← h]
  exact ⟨fun _ => y.diag _,fun _ _ => y.skew _ _⟩

theorem block_price (e : J → I) (q : I → ℤ) (i : H J) :
    price (q ∘ e) i = price q (both e i) := by cases i <;> rfl

theorem block_preserves (s : Span C e) (z : Split (lift C) (lift C) F)
    (h : Preserves q r F) : Preserves (q ∘ e) (r ∘ e) (block e F) := by
  refine ⟨block_iso s z h.toIso,?_⟩
  intro i j n
  rw [block_price,block_price]
  exact h.filtered n

theorem block_grow (s : Span C e) (w : e j₀ = i) (q : I → ℤ) (l : ℤ) :
    grow q i l ∘ e = grow (q ∘ e) j₀ l := by
  ext j
  simp only [Function.comp_apply,grow,← w,s.inj.eq_iff]

theorem block_along (s : Span C e) (z : Split (lift C) (lift C) F)
    (x : e k₀ = i) (y : e j₀ = j) (h : Along q i r j l F) :
    Along (q ∘ e) k₀ (r ∘ e) j₀ l (block e F) := by
  refine ⟨block_preserves s z h.base,?_⟩
  rw [←block_grow s x,←block_grow s y]
  exact block_preserves s z h.high

theorem block_part (s : Span C e) (F : Polar.Change I K) :
    block e (part (lift C) F) = block e F := by
  ext i j
  exact part_here ((span_lift s).mem i) ((span_lift s).mem j) _


end
end FastLDMI.Tier.Sectional
