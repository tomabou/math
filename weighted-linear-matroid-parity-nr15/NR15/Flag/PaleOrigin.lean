import NR15.Flag.PalePaint
import NR15.Flag.PaleProjection

/-! A white-only step is indexed by the one newly used pair,
if any, and the old choice. -/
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

def tag (seed : ∀ i,U i) (m : ↥T) : Option (Side seed m) → SideChoice seed m
  | none => choices _
  | some i => ⟨{i},by simp⟩

def merge (seed : ∀ i,U i) (m : ↥T) (b : SideChoice seed m) (a : U m) :=
  if g : a = seed m then side seed m b else slot seed m ⟨a,g⟩ b

def index (seed : ∀ i,U i) (m : ↥T) (q : Option (Side seed m)) := merge seed m (tag seed m q)

theorem merge_main (b : SideChoice seed m) (a : U m) : merge seed m b a m = a := by
  rw [merge]
  split
  next t => rw [side_at,t]
  exact slot_at _ _

theorem merge_side (b : SideChoice seed m) (a : U m) :
    erase seed m (merge seed m b a) = side seed m b := by
  rw [merge]
  split
  · exact Function.update_eq_self_iff.mpr (side_at b).symm
  exact erase_slot _ _

theorem merge_onto (seed : ∀ i,U i) (m : ↥T) (a : ∀ i,U i) :
    ∃ b, a = merge seed m b (a m) := by
  obtain ⟨⟨k,b⟩,e⟩ := (split seed m).onto (select seed a)
  refine ⟨b,?_⟩
  have t : a = (cards seed).symm ((split seed m).join (k,b)) := by
    rw [e]
    exact ((cards seed).symm_apply_apply _).symm
  cases k with
  | none =>
    change a = side seed m b at t
    rw [merge, t,side_at,dite_eq_left rfl]
  | some i =>
    change a = slot seed m i b at t
    rw [merge,t,slot_at,dite_eq_right i.prop]
end NR15.Flag.Ordered.Pale
