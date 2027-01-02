import NR15.Flag.PairReady
import NR15.Flag.PairPay

/-! Neither materialization rectangle charges for interactions
between two retained arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.PairGrid
open NR53 NR15.Run Finset NR15.Root DNS DNS.Spine Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {ι : Type} {T : ι → ℝ} {i j : ℕ}

open NR53.Skew NR15.Root.Flag NR15.Root.Loom
variable {K : Matrix I I F} {h : I → I} {χ : I → Bool}
    {G : Finset I} {b : I} {e : I → ℕ} {x : Input F} {s : Desk}


namespace Source
variable (z : Source h χ e b s) (u : ∀ i ∈ G, h i = b)
include z

theorem total : (group s).1.1.1 = Fintype.card I := by
  change s.1.1.1 = _
  rw [z.all.2,DNS.names,card_image_of_injective _ z.inj,card_univ]

theorem amount (v : ℕ → Bool) :
    (part s v).1 = #(univ.filter fun i => v (e i) = true) := by
  rw [part,(DNS.Chain.take_lists z.all v).2]
  unfold DNS.names
  rw [filter_image,card_image_of_injective _ z.inj]

theorem black : (group s).1.2.1 = #(Spine.dark χ univ) := by
  change (part s s.1.2).1 = _
  simp only [z.amount, z.color,Spine.dark]

include u
theorem others : (group s).2.1.1 ≤ quota G := by
  change (part s (light s)).1 ≤ _
  rw [z.amount,Loom.quota, ← card_univ, ← card_sdiff_of_subset (subset_univ G)]
  apply card_le_card
  intro i m
  obtain ⟨p,q⟩ := mem_filter.mp m
  exact mem_sdiff.mpr ⟨p,fun t => (z.side i).mp q (u i t)⟩

theorem small : (group s).2.2.1 ≤ darkQuota χ G := by
  change (part s (darkSide s)).1 ≤ _
  rw [z.amount,darkQuota,Spine.dark,Spine.dark,
    ← card_sdiff_of_subset (filter_subset_filter (fun i => χ i = true) (subset_univ G))]
  apply card_le_card
  intro i m
  obtain ⟨p,q⟩ := mem_filter.mp m
  rw [darkSide,Bool.and_eq_true,z.color,z.side] at q
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨p,q.2⟩,fun t => q.1 (u i (mem_filter.mp t).1)⟩

theorem cost_full : Tile.cells (group s).1.1 (group s).2.2 ≤ NR15.Root.TF.mass G χ := by
  rw [Tile.cells,z.total,NR15.Root.TF.mass]
  exact (Nat.mul_le_mul (Nat.le_succ _) ((z.small u).trans (Nat.le_succ _))).trans
    (Nat.le_add_right _ _)

theorem cost_dark : Tile.cells (group s).1.2 (group s).2.1 ≤ NR15.Root.TF.mass G χ := by
  rw [Tile.cells,z.black,Nat.mul_comm,NR15.Root.TF.mass]
  exact (Nat.mul_le_mul ((z.others u).trans (Nat.le_succ _)) (Nat.le_succ _)).trans
    (Nat.le_add_left _ _)

end Source
end NR15.Flag.Ordered.PairGrid

