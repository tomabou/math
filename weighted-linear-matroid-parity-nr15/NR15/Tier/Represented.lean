import NR15.Tier.Reweight

/-! Transport a tier basis along a lift of all competitors. Only the
retained representatives have to be lifted back. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Set Submodule
variable {F Y M K W L : Type} [Field F] [AddCommGroup M] [Module F M]
  [Preorder W] {v : Y → M} {w : Y → W} {l : L → Y}

theorem Tiers.restrict (h : Tiers F v w l) (j : K → Y) (a : L → K)
    (e : ∀ i, j (a i) = l i) : Tiers F (v ∘ j) (w ∘ j) a := by
  have f : j ∘ a = l := funext e
  constructor
  · rw [Function.comp_assoc,f]
    exact h.independent
  · intro d
    refine le_antisymm (above_comp_le _ _ _ _ _) ?_
    rw [Function.comp_assoc,Function.comp_assoc,f,h.complete]
    exact above_comp_le _ _ _ _ _

theorem Tiers.replace (h : Tiers F v w l) {u : K → M} {b : K → W}
    (j : K → Y) (a : L → K) (e : ∀ i, j (a i) = l i)
    (eq : ∀ k, ∃ t : F, t ≠ 0 ∧ v (j k) = t • u k) (val : ∀ k, b k = w (j k)) :
    Tiers F u b a := by
  rw [show b = w ∘ j from funext val]
  exact (Tiers.rescale_iff (v := u) (u := v ∘ j) eq).mp (h.restrict j a e)

theorem Tiers.push {N : Type} [AddCommGroup N] [Module F N] (h : Tiers F v w l)
    (p : M →ₗ[F] N) (inj : Function.Injective p) : Tiers F (p ∘ v) w l :=
  ⟨h.independent.map' p (LinearMap.ker_eq_bot.mpr inj),h.map p⟩

end NR15.Tier
