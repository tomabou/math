import NR15.Flag.OrderedCert

/-! The side word with highest priority and nonzero slope is
attached to every heavy arm. Changes of the corresponding column
are simultaneous, each modulo an earlier prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open Pf.Tag.Setting NR53.Wedge.Recover NR15.Root.Tags
variable {s : N → ℤ} {r t u : ℤ} {Y : Channel F N} {a : Choice o}

variable {E G L : Set N}
open Submodule

variable {l : Legs A start hub o stem v arm}
    {paint : J → ℤ} {b : Choice o}
local notation "V" => fun r => zone F (shaded E s r)
local notation "D" => special l order

open NR15.Tier
variable {I K : Type} [LinearOrder K] {trial : I → N → F}
  {key : I → K} {slot : J → Choice o → I} {cols : J → N → F} {w : I}
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

structure Aligned (l : Legs A start hub o stem v arm) (s : N → ℤ)
    (E G : Set N) (paint : J → ℤ) (order : J → ℕ)
    (trial : I → N → F) (key : I → K) (slot : J → Choice o → I)
    (a : Choice o) (cols : J → N → F) : Prop where
  ok : Certified l s E G paint
  gate : Ribbon A start hub o stem v arm order trial key slot
  succ : Heavy.slope A start hub (used stem v a) ≠ 0
  first : ∀ i b, key (slot i b) < key (slot i a) →
    Heavy.slope A start hub (used stem v b) = 0
  inj : Function.Injective order
  unique : Function.Injective key
  light : ∀ i, ordinary l order s E paint i →
    Simple l order (zone F (shaded E s (paint i))) i (cols i)
  inside : ∀ j, trial j ∈ zone F E
  tone : ∀ j, mono s (trial j)

namespace Aligned
variable (h : Aligned l s E G paint order trial key slot a cols)
include h

theorem principal (i : J) : slot i a ∈ greedy F trial key :=
  h.gate.primary l h.succ (h.first i)

theorem different : Function.Injective (fun i => slot i a) := by
  intro i j e
  change slot i a = slot j a at e
  apply h.inj
  exact le_antisymm (le_of_not_gt fun p => (h.gate.sorted _ _ p a a).ne (congrArg key e.symm))
    (le_of_not_gt fun p => (h.gate.sorted _ _ p a a).ne (congrArg key e))

theorem placed (i : J) : trial (slot i a) ∈ V (paint i) := by
  rw [h.gate.read]
  exact (h.ok.tint (paint i)).survives (h.ok.arm_mem i) h.succ

def saves (w : I) := ∃ i, slot i a = w ∧ ordinary l order s E paint i

omit h in
def useAt (l : Legs A start hub o stem v arm) (s : N → ℤ)
    (E : Set N) (paint : J → ℤ) (order : J → ℕ)
    (trial : I → N → F) (slot : J → Choice o → I)
    (a : Choice o) (cols : J → N → F) (w : I) :=
  if p : ∃ i, slot i a = w ∧ ordinary l order s E paint i then cols p.choose else trial w

local notation "M" => useAt l s E paint order trial slot a cols

theorem simple (q : ordinary l order s E paint i) : M (slot i a) = cols i := by
  unfold useAt
  split
  next p => exact congrArg cols (h.different p.choose_spec.1)
  next p => exact (p ⟨i,rfl,q⟩).elim

theorem leads (w : I) :
    Leads (before F trial key w) (trial w) (M w) := by
  unfold useAt
  split
  next p =>
    have z := h.gate.substitute (h.light _ p.choose_spec.2) h.succ
    rw [p.choose_spec.1] at z
    exact z
  exact ⟨1,one_ne_zero,by simp⟩

theorem color (w : I) : mono s (M w) := by
  unfold useAt
  split
  next p =>
    exact ⟨_,(shaded_iff.mp (h.light _ p.choose_spec.2).placed).2⟩
  exact h.tone _

end Aligned
end NR15.Flag.Ordered
