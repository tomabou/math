import NR15.Flag.OrderedCards
import NR15.Flag.GateClear

/-! Purity extends from true children to all products of displayed
columns by multilinearity. This identifies all nonunit channels with
their ordinary response vectors. -/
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

variable (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))
    (step : Step Q T P M j)

theorem all_empty (seed a : ∀ i,U i) :
    (select seed a).val = ∅ ↔ a = seed := by
  constructor
  · intro e
    funext i
    by_contra h
    let k : All seed := ⟨i,⟨a i,h⟩⟩
    have z := (mem_select seed a k).mpr rfl
    rw [e] at z
    exact notMem_empty _ z
  rintro rfl
  apply eq_empty_of_forall_notMem
  intro k h
  exact k.2.prop ((mem_select _ _ _).mp h)

include child step in
theorem pure_matrix [Fintype H] {a : ∀ i,U i} (n : a ≠ seed) :
    spoke F j (response (coord F j) (matrix M stem seed v a)) = matrix M stem seed v a := by
  let l := (select seed a).val.toList
  have t : l ≠ [] := by
    intro e
    apply n
    exact (all_empty _ _).mp (by simpa [l] using e)
  have b : Submodule.span F (Deck.present Q T l) ≤ LinearMap.ker
      (((spoke F j).comp (response (coord F j))).comp M - M) := by
    apply Submodule.span_le.mpr
    rintro y ⟨_,_,_,_,z,q⟩
    change spoke F j (response (coord F j) (M y)) - M y = 0
    obtain ⟨_,_,_,u⟩ := step.send z
    exact sub_eq_zero.mpr (step.pure u (q t))
  rw [product_eq]
  exact sub_eq_zero.mp (b ((deck child).packed (choice_nodup (select seed a))
    (fun i _ => (deck child).inside i)))

end NR15.Flag.Ordered
