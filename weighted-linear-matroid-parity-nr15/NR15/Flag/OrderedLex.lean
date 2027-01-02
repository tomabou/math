import NR15.Flag.OrderedSlot

/-! Lexicographic priority of heavy choices and a common ordering of
side words. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

variable {m : ↥T} {i j : Pick seed m} {a b : SideChoice seed m}

def sideKey (r : ∀ i,U i → ℕ) (seed : ∀ i,U i) (m : ↥T) :=
  other r ∘ side seed m

theorem sideKey_inj : Function.Injective (sideKey r seed m) := other_inj.comp side_inj

theorem key_slot (i : Pick seed m) (a : SideChoice seed m) :
    ordered r seed m (slot seed m i a) =
    toLex (OrderDual.toDual (r m i.val),sideKey r seed m a) := by
  rw [ordered,slot_at,erase_slot]
  rfl

theorem slots_lt (h : position seed r m i < position seed r m j) :
    ordered r seed m (slot seed m i a) < ordered r seed m (slot seed m j b) := by
  rw [key_slot,key_slot]
  exact Prod.Lex.left _ _ (prior_iff.mp h)

theorem side_lt :
    ordered r seed m (slot seed m i a) < ordered r seed m (slot seed m i b) ↔
      sideKey r seed m a < sideKey r seed m b := by
  rw [key_slot,key_slot]
  simp [Prod.Lex.toLex_lt_toLex]

theorem slots_prev (inj : Function.Injective (r m))
    (top : ∀ i, i ≠ seed m → r m (seed m) < r m i)
    (t : ∀ i,U i)
    (w : ordered r seed m t < ordered r seed m (slot seed m i a)) :
    ∃ j b, t = slot seed m j b ∧
      (position seed r m j < position seed r m i ∨ j = i) := by
  have le : r m i.val ≤ r m (t m) := by
    have d := Prod.Lex.monotone_fst _ _ w.le
    rw [key_slot] at d
    exact d
  have ne : t m ≠ seed m := fun p => (top i.val i.prop).not_ge (le.trans_eq (congrArg (r m) p))
  obtain ⟨j,b,rfl⟩ := locate t ne
  rw [slot_at] at le
  exact ⟨j,b,rfl,(lt_or_eq_of_le le).imp prior_iff.mpr
    (fun e => Subtype.ext (inj e.symm))⟩

end NR15.Flag.Ordered
