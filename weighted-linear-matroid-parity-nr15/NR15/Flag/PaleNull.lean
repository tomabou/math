import NR15.Flag.PaleProjection

/-! Colour implies the coefficient of the old black arm vanishes,
independently of the relative scale of the two responses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open scoped Classical
variable {F : Type} {m : ℕ}
variable {H : Type} [Field F]
  {A : Wedge.Form F (Fin m → F)} {d : Dual F (Fin m → F)} {L : (Fin m → F) →ₗ[F] (Fin m → F)}
  {j : Fin m} {h x y z u v : Fin m → F} {s : Fin m → ℤ}

theorem clears (p : A.val h u ≠ 0 → d v = 0)
    (q : A.val h v ≠ 0 → d u = 0) : d (paired A h u v) = 0 := by
  have a : A.val h u * d v = 0 :=
    if t : A.val h u = 0 then by rw [t,zero_mul] else by rw [p t,mul_zero]
  have b : A.val h v * d u = 0 :=
    if t : A.val h v = 0 then by rw [t,zero_mul] else by rw [q t,mul_zero]
  simp only [paired,twin,map_sub,map_smul,smul_eq_mul,a,b,sub_self]

theorem pale (s : Fin m → ℤ) (a : Compatible 0 s A A)
    (b : Wedge.Priced 0 s 0 (-s j) d d)
    (u₀ : solid s (-1) u) (v₀ : solid s (-1) v) :
    d (paired A (axis F j) u v) = 0 := by
  have n {x y : Fin m → F} (c : solid s (-1) x) (e : solid s (-1) y)
      (t : A.val (axis F j) x ≠ 0) : d y = 0 := by
    by_contra r
    obtain ⟨i,q,g⟩ := TF.supports r
    obtain ⟨l,t,h⟩ := TF.supports t
    have h₁ := ((a j).lower _ h).2
    have h₂ := (b.lower _ g).2
    rw [e i q] at h₂
    rw [c l t] at h₁
    omega
  exact clears (n u₀ v₀) (n v₀ u₀)
end NR15.Flag.Ordered.Pale
