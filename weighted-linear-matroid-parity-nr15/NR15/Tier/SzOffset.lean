import NR15.Tier.SzHandle
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}

def offset (σ : Option (I × I)) (B : Matrix I I F) (c : I → F) (h k i : I) :=
  B k i - factor σ B c h k * B h i

def aligned (σ : Option (I × I)) (B : Matrix I I F) (c : I → F)
    (p : I → ℤ) (h k i : I) :=
  if p k + p i = 0 then offset σ B c h k i else 0

theorem factor_ne (y : factor σ B c h k ≠ 0) :
    k ≠ h ∧ measure σ B c k ≠ 0 := by
  unfold factor at y
  split at y
  · exact (y rfl).elim
  exact ⟨by assumption,fun z => y (by rw [z,zero_div])⟩

theorem Handle.compensated (q : Handle R color h σ) (s : Scene R B c p α) :
    0 ≤ p k + p i ∨ offset σ B c h k i = 0 := by
  by_contra! y
  apply y.2
  have d : B k i = 0 := Classical.byContradiction fun x => y.1.not_ge (s.pair _ _ x)
  rw [offset,d,zero_sub,neg_eq_zero]
  by_cases m : factor σ B c h k = 0
  · rw [m,zero_mul]
  have a := q.bound s (factor_ne m).2
  have b : B h i = 0 := by
    by_contra b
    have := s.pair _ _ b
    omega
  rw [b,mul_zero]

theorem Handle.sharp (q : Handle R color h σ) (s : Scene R B c p α) :
    D.B k i - flash σ B c p h k * D.B h i = aligned σ B c p h k i := by
  rw [s.edge,s.edge,flash,aligned,offset]
  by_cases u : factor σ B c h k = 0
  · simp [u]
  by_cases y : B h i = 0
  · simp [y]
  have d := q.bound s (factor_ne u).2
  have a := s.pair _ _ y
  split_ifs <;> first | omega | simp

theorem Handle.grade (q : Handle R color h σ) (s : Scene R B c p α) :
    (D.B *ᵥ action h (flash σ B c p h) k) i = - aligned σ B c p h k i := by
  rw [← q.sharp s]
  change (D.B i) ⬝ᵥ action h (flash σ B c p h) k = _
  rw [action,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
    D.form.entry i k,D.form.entry i h]
  ring

theorem Handle.quiet (q : Handle R color h σ) (s : Scene R B c p α) :
    Quiet R color h (flash σ B c p h) i j a b ↔
    (a*(if α+p i = 0 then c i else 0) + b*(if α+p j = 0 then c j else 0) = 0 ∧
    ∀ k, localArm R color h k →
      a*aligned σ B c p h k i + b*aligned σ B c p h k j = 0) := by
  simp only [Quiet,s.source,q.grade s,mul_neg,← neg_add,neg_eq_zero]

end NR15.Petal
