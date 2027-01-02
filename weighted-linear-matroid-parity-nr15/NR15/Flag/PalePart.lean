import NR15.Flag.PaleOrigin

/-! The pair selection can be decoded without searching across
unrelated children. -/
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

def zoneOf (q : Side seed m) := q.val.1
def pick (q : Side seed m) : U (zoneOf q) := q.val.2.val

theorem other (q : Side seed m) : zoneOf q ≠ m := q.prop

theorem twin_zero (a : U m) (i : ↥T) (t : i ≠ m) :
    index seed m none a i = seed i := by
  let _ : DecidableEq (All seed) := fun a b => Classical.propDecidable (a = b)
  rw [index,← Function.update_of_ne t (seed m) (merge _ _ _ _)]
  change erase seed m (merge seed m _ _) i = _
  rw [merge_side]
  by_contra e
  let q : All seed := ⟨i,⟨_,e⟩⟩
  have s := (mem_select seed (side seed m (tag seed m none)) q).mpr rfl
  rw [side_eq] at s
  simp [Heavy.Split.attachSide,tag,choices] at s

theorem twin_at (q : Side seed m) (a : U m) :
    index seed m (some q) a (zoneOf q) = pick q := by
  let _ : DecidableEq (All seed) := fun a b => Classical.propDecidable (a = b)
  rw [index,← Function.update_of_ne (other q) (seed m) (merge _ _ _ _)]
  change erase seed m (merge seed m _ _) _ = _
  rw [merge_side]
  exact ((mem_select seed (side seed m (tag seed m (some q))) q.val).mp (by
    rw [side_eq]
    exact mem_image_of_mem _ (show q ∈ (tag seed m (some q)).val from mem_singleton_self _))).symm

theorem twin_away (q : Side seed m) (a : U m) {i : ↥T} (t : i ≠ m) (u : i ≠ zoneOf q) :
    index seed m (some q) a i = seed i := by
  let _ : DecidableEq (All seed) := fun a b => Classical.propDecidable (a = b)
  rw [index,← Function.update_of_ne t (seed m) (merge _ _ _ _)]
  change erase seed m (merge seed m _ _) i = _
  rw [merge_side]
  by_contra e
  let j : All seed := ⟨i,⟨_,e⟩⟩
  have z := (mem_select seed (side seed m (tag seed m (some q))) j).mpr rfl
  rw [side_eq] at z
  obtain ⟨t,h,p⟩ := mem_image.mp z
  have y : t = q := mem_singleton.mp h
  subst t
  exact u (congrArg Sigma.fst p.symm)
end NR15.Flag.Ordered.Pale
