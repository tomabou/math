import NR15.Flag.OrderedPriority

/-! Heavy slots and their side choices. Discarding the heavy slot
commutes with encoding. -/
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

abbrev SideChoice (seed : ∀ i,U i) (m : ↥T) :=
  Choice (owner seed ∘ small seed m)
def slot (seed : ∀ i,U i) (m : ↥T) (i : Pick seed m) (a : SideChoice seed m) :=
  (cards seed).symm ((split seed m).join (some i,a))
def side (seed : ∀ i,U i) (m : ↥T) (a : SideChoice seed m) :=
  (cards seed).symm ((split seed m).join (none,a))

variable {m : ↥T} {i j : Pick seed m} {a b : SideChoice seed m}

theorem slot_eq (i : Pick seed m) (a : SideChoice seed m) :
    select seed (slot seed m i a) = (split seed m).join (some i,a) :=
  (cards seed).apply_symm_apply _

theorem side_eq (a : SideChoice seed m) :
    select seed (side seed m a) = Heavy.Split.attachSide a :=
  (cards seed).apply_symm_apply ((split seed m).join (none,a))

theorem slot_at (i : Pick seed m) (a : SideChoice seed m) :
    slot seed m i a m = i.val := by
  letI : DecidableEq (All seed) := fun a b => Classical.propDecidable (a = b)
  have t : big seed m i ∈ (select seed (slot seed m i a)).val := by
    rw [slot_eq]
    exact mem_insert_self _ _
  exact ((mem_select _ _ _).mp t).symm

theorem side_at (a : SideChoice seed m) :
    side seed m a m = seed m := by
  by_contra h
  let i : Pick seed m := ⟨_,h⟩
  have t := (mem_select seed (side seed m a) (big seed m i)).mpr rfl
  rw [side_eq] at t
  exact (split seed m).fresh a i t

theorem side_inj : Function.Injective (side seed m) := by
  letI : DecidableEq (All seed) := fun a b => Classical.propDecidable (a = b)
  intro a b e
  have k := congrArg (select seed) e
  rw [side_eq,side_eq] at k
  exact Subtype.ext ((Finset.image_injective (split seed m).inj) (congrArg Subtype.val k))

theorem erase_slot (i : Pick seed m) (a : SideChoice seed m) :
    erase seed m (slot seed m i a) = side seed m a := by
  letI : DecidableEq (All seed) := fun a b => Classical.propDecidable (a = b)
  apply faithful seed
  apply Subtype.ext
  ext k
  by_cases p : k.1 = m
  · have t : k ∉ (select seed (side seed m a)).val := by
      rw [side_eq]
      exact fun g => (split seed m).sides a _ g (congrArg Subtype.val p)
    rw [iff_false_intro t,iff_false,mem_select]
    have q : erase seed m (slot seed m i a) k.1 = seed k.1 := by
      rw [p,erase,Function.update_self]
    exact fun g => k.2.prop (g.trans q)
  have z : k ≠ big seed m i := fun h => p (congrArg Sigma.fst h)
  rw [mem_select,erase,Function.update_of_ne p,← mem_select,slot_eq,side_eq]
  change k ∈ insert (big seed m i) _ ↔ _
  exact (mem_insert.trans (or_iff_right z))

theorem locate (a : ∀ i,U i) (e : a m ≠ seed m) :
    ∃ i b, a = slot seed m i b := by
  obtain ⟨⟨i,b⟩,h⟩ := (split seed m).onto (select seed a)
  have t : a = (cards seed).symm ((split seed m).join (i,b)) := by
    rw [h]
    exact ((cards seed).symm_apply_apply _).symm
  cases i with
  | none => exact (e (t ▸ side_at b)).elim
  | some i => exact ⟨_,_,t⟩

end NR15.Flag.Ordered
