import NR15.Tier.Projection
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Price is the primary order. A second objective only needs to be
respected within an individual homogeneous price and colour block. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Submodule Set Module
variable {F M I Y K W : Type} [Field F] [AddCommGroup M] [Module F M]
  [LinearOrder K] [LinearOrder W] {v : Y → M} {key : Y → K} {w : Y → W}

def BlockOrder (F : Type) [Field F] [Module F M]
    (v : Y → M) (key : Y → K) (w : Y → W) :=
  ∀ y, v y ≠ 0 → ∃ f : M →ₗ[F] M, f (v y) = v y ∧
    ∀ x, key x ≤ key y → f (v x) = 0 ∨ (w y ≤ w x ∧ f (v x) = v x)

theorem BlockOrder.tiers [Finite Y] (inj : Function.Injective key)
    (h : BlockOrder F v key w) :
    Tiers F v w ((↑) : greedy F v key → Y) := by
  classical
  refine ⟨greedy_indep _ _ inj,?_⟩
  intro d
  refine le_antisymm (above_comp_le ..) (above_le ?_)
  intro y m
  by_cases z : v y = 0
  · rw [z];exact zero_mem _
  obtain ⟨f,e,p⟩ := h y z
  have t := greedy_tiers F v (w := OrderDual.toDual ∘ key) inj (fun _ _ h => h.le)
  have q := mem_map_of_mem (f := f) (t.expand (y := y) le_rfl)
  rw [e,above_map] at q
  refine (show above F _ _ _ ≤ above F (v ∘ ((↑) : greedy F v key → Y)) (w ∘ (↑)) d
      from ?_) q
  apply above_le
  intro i hi
  rw [Function.comp_apply,Function.comp_apply]
  rcases p i.val hi with a|⟨a,r⟩
  · rw [a]; exact zero_mem _
  rw [r]
  exact mem_above (w := w ∘ ((↑) : greedy F v key → Y)) (y := i) F _ (m.trans a)

variable {z : Y → I → F} {a : I → ℤ} {c : Y → ℤ}

theorem live_subset (h : Lower a c z)
    (ord : ∀ x y, z x ≠ 0 → z y ≠ 0 → key x < key y → c x ≤ c y) :
    greedy F (equalPart a c z) key ⊆ greedy F z key := by
  intro y hy hn
  have m : z y ≠ 0 := by
    intro e
    exact greedy_nonzero hy (by rw [equalPart,e,map_zero])
  apply hy
  have aux : (before F z key y).map (layer F a (c y)) ≤
      before F (equalPart a c z) key y := by
    rw [before_map]
    apply before_le
    intro x hx
    rw [Function.comp_apply]
    by_cases n : z x = 0
    · rw [n,map_zero];exact zero_mem _
    rcases (ord x y n m hx).eq_or_lt with eq|lt
    · rw [← eq]
      exact mem_before F (equalPart a c z) hx
    have ez : layer F a (c y) (z x) = 0 := by
      ext i
      by_cases e : a i = c y
      · simp [layer,e,h x i (e.symm ▸ lt)]
      · simp [layer,e]
    rw [ez]; exact zero_mem _
  exact aux (mem_map_of_mem hn)

end NR15.Tier
