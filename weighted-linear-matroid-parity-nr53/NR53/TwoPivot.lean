import NR53.Exceptional

/-! The two-by-two pivot identity. A freely weighted internal edge
can be deleted, or both of its axes can be used externally. This is
the nonvanishing version of the expansion in P.4.3. -/
set_option autoImplicit false
namespace NR53.Skew
open Matrix Filter
variable {F I : Type} [Field F] [Fintype I]
  {A : Matrix I I F} {c d x : I → F} {r a b t : F}

theorem pivot_equation (h : r*a = 1) (f : r*t + d ⬝ᵥ x = 0) (g : c ⬝ᵥ x = b*r) :
    (A+a • biv c d) *ᵥ x = 0 ↔ A *ᵥ x = t • c + b • d := by
  have u : a * (d ⬝ᵥ x) = -t := by
    rw [eq_neg_of_add_eq_zero_right f,mul_neg,← mul_assoc,mul_comm a r,h,one_mul]
  have v : a * (c ⬝ᵥ x) = b := by rw [g,mul_comm, mul_assoc,h,mul_one]
  rw [add_mulVec,smul_mulVec,biv_action,smul_sub,smul_smul,smul_smul,u,v,neg_smul,
    ← neg_add',add_neg_eq_zero]

theorem pivot_iff (h : r*a = 1) :
    Test A c d r ↔ Regular (A+a • biv c d) := by
  constructor
  · intro ok x p
    let t := -(a*(d ⬝ᵥ x))
    let b := a*(c ⬝ᵥ x)
    have f : r*t + d ⬝ᵥ x = 0 := by
      unfold t
      rw [mul_neg,← mul_assoc,h,one_mul,neg_add_cancel]
    have g : c ⬝ᵥ x = b*r := by
      unfold b
      rw [mul_comm _ r,← mul_assoc,h,one_mul]
    have e := ok (cons b (cons t x)) (kernel_eq.mpr ⟨f,g,(pivot_equation h f g).mp p⟩)
    exact (cons_eq_zero.mp (cons_eq_zero.mp e).2).2
  · intro ok z p
    obtain ⟨b,y,rfl⟩ := split z
    obtain ⟨t,x,rfl⟩ := split y
    rw [kernel_eq] at p
    have e := ok x ((pivot_equation h p.1 p.2.1).mpr p.2.2)
    subst x
    have w : r ≠ 0 := by intro q; simp [q] at h
    have u := p.1
    have v := p.2.1
    rw [dotProduct_zero,add_zero] at u
    rw [dotProduct_zero] at v
    rw [(mul_eq_zero.mp u).resolve_left w,(mul_eq_zero.mp v.symm).resolve_right w,
      cons_zero,cons_zero]

theorem expand_pair (z : Alt A) (q : F) (h : Regular (A-a • biv c d)) :
    Regular A ∨ Test A c d q := by
  by_cases e : a = 0
  · left; simpa [e] using h
  have m : (-a)⁻¹*(-a) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr e)
  rw [sub_eq_add_neg,← neg_smul] at h
  by_cases p : Regular A
  · exact Or.inl p
  · exact Or.inr (((pivot_iff m).mpr h).singular z p _)

theorem generic_pair (z : Alt A) (h : Regular A ∨ Test A c d r) :
    ∀ᶠ a : F in cofinite, Regular (A-a • biv c d) := by
  by_cases p : Regular A
  · obtain ⟨x,e⟩ := p.surj c
    have m := (Poly.affine 1 (-(d ⬝ᵥ x))).nz (t := 0) (by simp)
    refine (m.and (eventually_cofinite_ne (0:F))).mono ?_
    rintro a ⟨b,k⟩
    rw [sub_eq_add_neg,← neg_smul,← pivot_iff (inv_mul_cancel₀ (neg_ne_zero.mpr k)),p.test z e]
    intro u
    apply b
    have w := congrArg (fun y => -a*y) u
    rwa [mul_add,mul_inv_cancel₀ (neg_ne_zero.mpr k),neg_mul,mul_zero,← mul_neg] at w
  · refine (eventually_cofinite_ne (0:F)).mono ?_
    intro a k
    rw [sub_eq_add_neg,← neg_smul,← pivot_iff (inv_mul_cancel₀ (neg_ne_zero.mpr k))]
    exact (h.resolve_left p).singular z p _

end NR53.Skew
