import NR15.Tier.SzClock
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
variable {d₀ : ℕ} {fire : Prop}

theorem pre_base (s : Scene R B c p α) (m : B h ⬝ᵥ g.vec j ≠ 0) :
    0 ≤ p h + p j := by
  by_contra w
  apply m
  apply sum_eq_zero
  intro i _
  by_cases y : B h i = 0
  · rw [y,zero_mul]
  by_cases z : g.vec j i = 0
  · rw [z,mul_zero]
  exact False.elim $ w (by rw [← s.uniform g j i z];exact s.pair _ _ y)

theorem offset_apply :
    offset σ B c h k ⬝ᵥ x =
    B k ⬝ᵥ x - factor σ B c h k * (B h ⬝ᵥ x) := by
  change (B k - factor σ B c h k • B h) ⬝ᵥ x = _
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]

theorem split_contact (q : Handle R color h σ) (s : Scene R B c p α)
    (u : Core g color h) (a₀ : g.point h = h) (z : g.point k = h) :
    offset σ B c h k ⬝ᵥ g.vec j = g.vec k ⬝ᵥ B *ᵥ g.vec j ∨
      (factor σ B c h k ≠ 0 ∧ p k ≠ p h ∧ 0 ≤ p h + p j) := by
  rw [offset_apply,show g.vec k = axis F k - g.coeff k • axis F (g.point k) from rfl,q.retain s u a₀ z,z,sub_dotProduct,smul_dotProduct,
    axis_dot,axis_dot,smul_eq_mul,flash]
  split
  · exact .inl rfl
  next p =>
    by_cases v : factor σ B c h k = 0
    · rw [v];exact .inl rfl
    by_cases l : B h ⬝ᵥ g.vec j = 0
    · left
      change _ = B k ⬝ᵥ g.vec j - 0*(B h ⬝ᵥ g.vec j)
      rw [l,mul_zero,zero_mul]
    exact .inr ⟨v,Ne.symm p,pre_base s l⟩

theorem speed_bound (l : 0 ≤ p h+p j) (d : ℕ) (g : Guide E) :
    p k-p h-2*d ≤ p k+p j+(d:ℤ)*(-1+g.velocity j) := by
  rcases g.possible j with a|a|a <;> rw [a] <;> linarith

theorem Handle.lower (q : Handle R color h σ) (s : Scene R B c p α)
    (u : Core g color h) (a₀ : g.point h = h)
    (v : Protected g B c p α d₀ fire)
    (z : g.point k = h) (y : g.active k)
    (m : g.point j ≠ h) (b : g.velocity j ≤ 0)
    (t : offset σ B c h k ⬝ᵥ g.vec j ≠ 0) :
    Holds fire (p k+p j+(d₀:ℤ)*(-1+g.velocity j)) := by
  rcases split_contact (j:=j) q s u a₀ z with e|⟨l,c,d⟩
  · rw [e] at t
    exact v.lower y b (by rw [z];exact m.symm) t
  exact (q.limit s u a₀ v z y l c).shift (speed_bound d _ g)

def Reaches (σ : Option (I × I)) (B : Matrix I I F) (c : I → F)
    (p : I → ℤ) (h k : I) (d : ℕ) :=
  factor σ B c h k ≠ 0 ∧ p k - p h = 2*d

theorem Handle.alternate (q : Handle R color h σ) (s : Scene R B c p α)
    (u : Core g color h) (a₀ : g.point h = h)
    (v : Protected g B c p α d₀ fire)
    (z : g.point k = h) (y : g.active k)
    (t : g.vec k ⬝ᵥ B *ᵥ g.vec j ≠ 0)
    (e : p k+p j+(d₀:ℤ)*(-1+g.velocity j) = 0) :
    offset σ B c h k ⬝ᵥ g.vec j ≠ 0 ∨ Reaches σ B c p h k d₀ := by
  rcases split_contact (j:=j) q s u a₀ z with x|⟨l,c,d⟩
  · exact .inl (x ▸ t)
  have m := (q.limit s u a₀ v z y l c).1
  have b := speed_bound (k:=k) d d₀ g
  exact .inr ⟨l,by omega⟩

end NR15.Petal
