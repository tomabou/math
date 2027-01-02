import NR15.Tier.Padding

/-! Restrict a common-support bound through mandatory/forbidden pairs,
a linear map and columnwise rescalings. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open Active Finset
variable {F I J M N : Type} [Field F] [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N]

def Covered (F : Type) [Field F] [Module F M] (v : Label I → M) (n : ℕ) :=
  ∀ key, Price key → ∃ S : Finset I, 2*S.card ≤ n ∧
    ∀ x ∈ greedy F v key, (x \ S).card ≤ 1

theorem Covered.restrict {v : Label I → M} {u : Label J → N} {n : ℕ}
    (h : Covered F u n) (p : Padding I J) (f : N →ₗ[F] M)
    (r : ∀ x, ∃ t : F, t ≠ 0 ∧ v x = t • f (u (p.lift x))) :
    Covered F v n := by
  intro k price
  obtain ⟨w,b,ord⟩ := p.first price
  obtain ⟨s,q,g⟩ := h w b
  refine ⟨p.pull s,(Nat.mul_le_mul_left _ (p.card_pull s)).trans q,?_⟩
  intro x hx
  rw [greedy_of_rescale (v := f ∘ (u ∘ p.lift)) F r k] at hx
  have a := greedy_map_subset f (u ∘ p.lift) k hx
  refine p.pull_covers _ _ (g _ ?_)
  intro z
  apply a
  refine before_le ?_ z
  intro y hy
  obtain ⟨t,l,rfl⟩ := ord x y hy
  exact mem_before (key := k) (x := t) F (u ∘ p.lift) l

end NR15.Tier.Exterior
