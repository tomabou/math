import NR15.Tier.Projection

/-!
Price decoding need only be exact on live labels. Equality of the
filtrations suffices for arbitrary cost assignments to zero columns.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Set Submodule
variable {F Y M K W L : Type} [Field F] [AddCommGroup M] [Module F M]
  [Preorder W] {v u : Y → M} {w w' : Y → W} {l : L → Y}

theorem above_of_reweight (F : Type) [Field F] [Module F M]
    (hw : ∀ y, v y ≠ 0 → w y = w' y) (d : W) :
    above F v w d = above F v w' d := by
  apply le_antisymm <;> apply above_le <;> intro y h
  · by_cases n : v y = 0
    · rw [n]; exact zero_mem _
    exact mem_above F _ ((hw _ n) ▸ h)
  · by_cases n : v y = 0
    · rw [n]; exact zero_mem _
    exact mem_above F _ ((hw _ n).symm ▸ h)

theorem Tiers.reweight (h : Tiers F v w l) (hw : ∀ y, v y ≠ 0 → w y = w' y) :
    Tiers F v w' l := by
  refine ⟨h.independent, fun d => ?_⟩
  have e : ∀ i, (v ∘ l) i ≠ 0 → (w ∘ l) i = (w' ∘ l) i := fun i => hw (l i)
  rw [← above_of_reweight F hw, ← above_of_reweight F e, h.complete]

theorem Tiers.rescale (h : Tiers F v w l) (r : ∀ y, ∃ t : F, t ≠ 0 ∧ u y = t • v y) :
    Tiers F u w l := by
  choose t n e using (show ∀ y, ∃ t : F, t ≠ 0 ∧ u y = t • v y from r)
  have e' : u ∘ l = fun i => t (l i) • (v ∘ l) i := funext (fun i => e (l i))
  constructor
  · rw [e']
    exact h.independent.units_smul (fun i => Units.mk0 (t (l i)) (n (l i)))
  · intro d
    have f : ∀ i, ∃ t : F, t ≠ 0 ∧ (u ∘ l) i = t • (v ∘ l) i := fun i => r (l i)
    rw [above_of_rescale F r, above_of_rescale F f, h.complete]

theorem Tiers.rescale_iff
    (r : ∀ y, ∃ t : F, t ≠ 0 ∧ u y = t • v y) : Tiers F u w l ↔ Tiers F v w l := by
  refine ⟨fun h => h.rescale ?_, fun h => h.rescale r⟩
  intro y
  obtain ⟨t, n, e⟩ := r y
  exact ⟨t⁻¹, inv_ne_zero n, by rw [e, inv_smul_smul₀ n]⟩

end NR15.Tier
