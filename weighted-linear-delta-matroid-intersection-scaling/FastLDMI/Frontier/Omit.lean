import FastLDMI.Frontier.Turn

/-!
# Dropping the upper auxiliary in a trial

For a changed branch we impose the flat condition by omitting the first
of its two auxiliary axes from that particular principal restriction.
The matrix itself is unchanged.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}
variable {G G' : Grid V U K} {v w : V ⊕ U → K}

omit [Fintype V] [Fintype U] in
theorem fresh_column (b : V) (u : U) (j : V) (i : V ⊕ U) :
    fresh K b u i (inl j) = if j = b then 0 else (1 : Grid V U K) i (inl j) := by
  rcases i with i|i <;> by_cases e : j = b <;>
    simp [fresh,vecMulVec_apply,one_apply,Star.unitVec,Pi.single_apply,e]

omit [Fintype V] [Fintype U] in
theorem tie_core (b : V) (u : U) (i j : V) : tie K b u (inl i) (inl j) = 0 := by
  simp [tie,spoke,vecMulVec_apply]

theorem core_relocate (a : Alt G) (b : V) (u : U) :
    core (relocate G b u) = clean b (core G) := by
  ext i j
  have value (k : V ⊕ U) :
      ((fresh K b u)ᵀ * G) (inl i) k =
        if i = b then 0 else G (inl i) k := by
    rw [Matrix.mul_apply]
    by_cases e : i = b
    · simp [transpose_apply,fresh_column,e]
    · simp [transpose_apply,fresh_column,e,one_apply,ite_mul]
  change relocate G b u (inl i) (inl j) = _
  rw [relocate,Matrix.add_apply,tie_core,add_zero,Matrix.mul_apply]
  by_cases g : i = b
  · subst i; simp [value,clean_here b (core_alt a)]
  by_cases h : j = b
  · subst j
    rw [(clean_alt b (core_alt a)).skew,clean_here b (core_alt a),neg_zero]
    simp [fresh_column]
  rw [clean_away g h]
  simp [value,g,fresh_column,h,one_apply,mul_ite,core]

omit [Fintype V] in
theorem clean_neg (b : V) (B : Matrix V V K) : clean b (-B) = -clean b B := by
  ext i j
  simp only [clean,spoke,Matrix.sub_apply,Matrix.neg_apply,vecMulVec_apply,Pi.neg_apply]
  ring

theorem Pull.omitted (a : Alt G) (b : V) (u : U) :
    Pull (relocate G b u) ∅ (turn K {b} * slide (-core G) * turn K {b}) := by
  have c := Pull.start (relocate_alt a b u)
  rw [core_relocate a] at c
  have z := alt_neg (core_alt a)
  refine c.equiv (((turn_iso ..).mul (slide_iso z)).mul (turn_iso ..)) (fun x => ?_)
  rw [turn_decompose b z,clean_neg,← mulVec_mulVec,basis_mv]
  have w : IsUnit ((fork b ((-core G) b))⁻¹)ᵀ.det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det _ (fork_unit (z.diag b))
  exact ⟨unit_iff.mp w _,fun e => by
    change _ *ᵥ mom _ = 0
    rw [e,mulVec_zero]⟩

end
end FastLDMI.Polar.Frontier
