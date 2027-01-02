import NR15.Root.RayTest

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


def row (f g x : I → F) := (f ⬝ᵥ x) • g - (g ⬝ᵥ x) • f
def det (f g x y : I → F) := (f ⬝ᵥ x) * (g ⬝ᵥ y) - (g ⬝ᵥ x) * (f ⬝ᵥ y)

theorem eval (f g x y : I → F) : row f g x ⬝ᵥ y = det f g x y := by
  rw [row,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,det]
theorem exchange (f g x y : I → F) : det f g x y = -det g f x y := by
  rw [det,det,neg_sub]
theorem flip (f g x y : I → F) : det f g x y = -det f g y x := by
  rw [det,det]; ring
theorem mirror (f g x y : I → F) : det f g x y = det x y f g := by
  rw [det,det,dotProduct_comm f x,dotProduct_comm g y,dotProduct_comm g x,dotProduct_comm f y,mul_comm (x ⬝ᵥ g)]
theorem self (f g x : I → F) : det f g x x = 0 := by rw [det,mul_comm,sub_self]
theorem Hit.swap (v : Hit K S f g) : Hit K S g f :=
  fun _ b c d => v _ b d c

theorem Hit.scale (v : Hit K S f g) (p : Rad K S x) (q : Rad K S y)
    (n : f ⬝ᵥ x ≠ 0) (u : det f g x y = 0) : ∃ r : F, y = r • x := by
  let r := (f ⬝ᵥ y)/(f ⬝ᵥ x)
  refine ⟨r,q.eq_of_scale (p.smul r) v ?_ ?_⟩
  · rw [dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ n]
  rw [dotProduct_smul,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff n,mul_comm]
  rw [det,sub_eq_zero,mul_comm (g ⬝ᵥ x)] at u
  exact u

theorem Hit.parallel (v : Hit K S f g) (p : Rad K S x) (q : Rad K S y)
    (n : x ≠ 0) (u : det f g x y = 0) : ∃ r : F, y = r • x := by
  by_cases m : f ⬝ᵥ x = 0
  · exact v.swap.scale p q (fun z => n (v _ p m z))
      (by rw [exchange,u,neg_zero])
  exact v.scale p q m u

theorem Hit.nonzero (v : Hit K S f g) (p : Rad K S x) (q : Rad K S y)
    (n : x ≠ 0) (m : y ≠ 0) (t : On Q x) (u : On T y) (a : Disjoint Q T) :
    det f g x y ≠ 0 := by
  intro b
  obtain ⟨r,e⟩ := v.parallel p q n b
  apply m
  ext i
  by_cases d : i ∈ T
  · rw [e,Pi.smul_apply,t i (fun l => disjoint_left.mp a l d),smul_zero]; rfl
  exact u i d

theorem Ray.of_det (v : Rad K S x) (b : c ⬝ᵥ x = 0)
    (p : ∀ y, Rad K S y → c ⬝ᵥ y = 0 → y ≠ 0 → det f g y z ≠ 0) (n : x ≠ 0) :
    Ray K S c x := by
  have a : Hit K S c (row f g z) := by
    intro y t r u
    by_contra q
    exact p _ t r q (by rw [flip,← eval,u,neg_zero])
  refine ⟨v,b,n,?_⟩
  intro y t m
  exact a.parallel v t n (by rw [det,b,m,zero_mul,mul_zero,sub_self])

theorem hit_of_span (m : ∀ z, Rad K S z → ∃ r s : F, z = r • x + s • y)
    (n : det f g x y ≠ 0) : Hit K S f g := by
  intro z u a b
  obtain ⟨r,s,rfl⟩ := m _ u
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at a b
  have r₀ : r = 0 := (mul_eq_zero.mp (show r * det f g x y = 0 by
    unfold det; linear_combination (g ⬝ᵥ y)*a - (f ⬝ᵥ y)*b)).resolve_right n
  have s₀ : s = 0 := (mul_eq_zero.mp (show s * det f g x y = 0 by
    unfold det; linear_combination (f ⬝ᵥ x)*b - (g ⬝ᵥ x)*a)).resolve_right n
  rw [r₀,s₀,zero_smul,zero_smul,add_zero]

end NR15.Root.Flag
