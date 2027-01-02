import NR15.Flag.PaleOrigin

/-! Reduction to terms with a single side child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open scoped Classical
variable {F N H : Type} [Field F] [DecidableEq N] [Fintype N]
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} {L : (N → F) →ₗ[F] (N → F)}
  {j : N} {h x y z u v : N → F} {s : N → ℤ}

variable [DecidableEq H] [Fintype H]
    {T : Set H} [Fintype ↥T] {U : ↥T → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {seed : ∀ i,U i} {m : ↥T} {r : ∀ i,U i → ℕ}
    {stem : H → N} {w : ∀ i,U i → N → F}
    {π : ↥T → ℕ}

local notation "Y" => sheet A d stem seed w
local notation "P" => lights seed m
local notation "V" => wings seed w m
local notation "j₁" => stem (Subtype.val m)
variable (left : ∀ i, s (stem (lights seed m i)) = -1)
  (right : ∀ i, solid s (-1) (wings seed w m i))
  (binary : ∀ i, s i = 1 ∨ s i = -1)
  (color : Compatible 0 s A A) (ray : Wedge.Priced 0 s 0 (-s (stem m.val)) d d)
  {tone : U m → ℤ} (core : ∀ a, a ≠ seed m → solid s (tone a) (w m a))
  (bits : ∀ a, a ≠ seed m → tone a = 1 ∨ tone a = -1)

theorem light_side (b : SideChoice seed m) :
    Y (side seed m b) = test A d (used stem V b) := by
  rw [sheet,Function.comp_apply,side_eq,responseOn,Function.comp_apply,
    Heavy.Split.side_word]
  rfl

theorem full_side (b : SideChoice seed m) (i : Pick seed m) :
    Y (slot seed m i b) = Heavy.update A d j₁ (used stem V b) (w m i.val) := by
  rw [sheet,Function.comp_apply,slot_eq,responseOn,Function.comp_apply,
    (split seed m).joint_word]
  rfl

include left right binary color ray core bits
theorem classify (a : ∀ i,U i) (g : Y a ≠ 0) :
    (a = index seed m none (a m) ∧ a m ≠ seed m) ∨
    (∃ q : Side seed m, a = index seed m (some q) (a m) ∧ (a m = seed m ∨ tone (a m) = 1)) := by
  obtain ⟨b,e⟩ := merge_onto seed m a
  have u : Y (merge seed m b (a m)) ≠ 0 := e ▸ g
  rw [merge] at u
  have h : (b.val.card = 0 ∧ a m ≠ seed m) ∨ (b.val.card = 1 ∧ (a m = seed m ∨ tone (a m) = 1)) := by
    split at u
    next t =>
      rw [light_side] at u
      exact Or.inr ⟨(alone left right binary color ray b u).1,Or.inl t⟩
    next t =>
      rw [full_side] at u
      rcases together left right binary color ray b (core _ t) (bits _ t) u with l|⟨l,r⟩
      · exact Or.inl ⟨l,t⟩
      exact Or.inr ⟨l,Or.inr r⟩
  rcases h with ⟨k,t⟩|⟨k,t⟩
  · rw [show b = tag seed m none from Subtype.ext (card_eq_zero.mp k)] at e
    exact Or.inl ⟨e,t⟩
  obtain ⟨q,v⟩ := card_eq_one.mp k
  rw [show b = tag seed m (some q) from Subtype.ext v] at e
  exact Or.inr ⟨q,e,t⟩
end NR15.Flag.Ordered.Pale
