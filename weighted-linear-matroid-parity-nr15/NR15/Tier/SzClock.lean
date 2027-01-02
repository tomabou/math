import NR15.Tier.SzRoles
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

theorem Hand.det (m : Hand g h i j a) :
    slope c (B k) i j =
      ((B k) ⬝ᵥ g.vec i)*c j - B k j * (c ⬝ᵥ g.vec i) := by
  simp only [slope,m.one,dotProduct_sub,dotProduct_smul,dot_axis,smul_eq_mul]
  ring

theorem Hand.limit (m : Hand g h i j a) (v : Protected g B c p α d₀ fire)
    (z : g.point k = h) (y : g.active k) (w : g.vec k = axis F k)
    (l : slope c (B k) i j ≠ 0) :
    Holds fire (p k+α+p i+p j-2*d₀) := by
  have q : g.point k ≠ g.point i := by rw [z];exact m.away.symm
  rw [m.det] at l
  by_cases e : (B k ⬝ᵥ g.vec i)*c j = 0
  · rw [e,zero_sub,neg_ne_zero] at l
    obtain ⟨b,d⟩ := mul_ne_zero_iff.mp l
    have a₁ := v.down m.fall d
    have a₂ := v.cross k j (by rw [m.pair];exact q) (by
      rw [w,m.two,axis_dot]
      change B k ⬝ᵥ axis F j ≠ 0
      rwa [dot_axis])
    have a₃ := a₂.1
    rw [m.rise,(g.falls _).mpr y,neg_add_cancel,mul_zero,add_zero] at a₃
    exact a₁.shift (by omega)
  obtain ⟨b,d⟩ := mul_ne_zero_iff.mp e
  have a₁ := v.both y m.fall q (by rw [w,axis_dot];exact b)
  have a₂ := (v.source j (by rw [m.two,dot_axis];exact d)).1
  rw [m.rise,neg_add_cancel,mul_zero,add_zero] at a₂
  exact a₁.shift (by omega)

theorem Handle.limit (q : Handle R color h σ) (s : Scene R B c p α)
    (u : Core g color h) (a₀ : g.point h = h)
    (v : Protected g B c p α d₀ fire)
    (z : g.point k = h) (y : g.active k) (d : factor σ B c h k ≠ 0)
    (e : p k ≠ p h) : Holds fire (p k-p h-2*d₀) := by
  have w : g.vec k = axis F k := by
    rw [Guide.vec,q.retain s u a₀ z,flash,ite_eq_right e.symm,zero_smul,sub_zero]
  have t := (lift_measure s q.ne).1
  have b := (factor_ne d).2
  cases σ with
  | none =>
    rw [excess] at t
    exact (v.down y (by rw [w,dot_axis];exact b)).shift (by omega)
  | some l =>
    obtain ⟨i,j⟩ := l
    rw [excess] at t
    rcases q.hand u a₀ with r|r
    · exact (r.limit v z y w b).shift (by omega)
    have m : slope c (B k) j i ≠ 0 := by
      exact fun x => b (show slope c (B k) i j = 0 by
        rw [slope] at x ⊢
        linear_combination -x)
    exact (r.limit v z y w m).shift (by omega)

end NR15.Petal
