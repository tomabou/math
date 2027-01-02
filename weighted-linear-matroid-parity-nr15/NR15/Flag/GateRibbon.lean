import NR15.Flag.OrderedFree
import NR15.Flag.GateSimple

/-! Greedy selection with heavy priority. The first successful side
choice is selected for every heavy arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open NR15.Tier NR15.Flag.Ordered
variable {I K : Type} [LinearOrder K]
  {trial : I → N → F} {key : I → K} {slot : J → Choice o → I}
  {V : Submodule F (N → F)} {l : Legs A start hub o stem v arm}
  {a d : Choice o} {t : I}
local notation "G" => gate A start hub o stem v arm order
local notation "P" => upper A start hub o stem v arm order
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

structure Ribbon (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F) (arm : J → N → F)
    (order : J → ℕ) (trial : I → N → F) (key : I → K)
    (slot : J → Choice o → I) : Prop where
  read : ∀ i a, trial (slot i a) = Heavy.update A start hub (used stem v a) (arm i)
  sorted : ∀ i j, order i < order j → ∀ a b, key (slot i a) < key (slot j b)
  prev : ∀ i a t, key t < key (slot i a) →
    ∃ j b, t = slot j b ∧ (order j < order i ∨ j = i)

namespace Ribbon
variable (h : Ribbon A start hub o stem v arm order trial key slot)
include h

theorem prev_le (a : Choice o) : (G i).initial ≤ before F trial key (slot i a) := by
  apply covers.le
  intro j w d
  rw [← h.read j d]
  exact mem_before _ trial (h.sorted _ _ w _ _)

theorem next_le (a : Choice o) : before F trial key (slot i a) ≤ P i := by
  apply before_le
  intro t p
  obtain ⟨j,b,rfl,q⟩ := h.prev _ _ _ p
  rw [h.read]
  have r : j ∈ insert i (prior order i) := Or.symm q
  exact reached A start hub o stem v arm (insert i (prior order i)) j r b

theorem primary (l : Legs A start hub o stem v arm)
    (s : R a ≠ 0)
    (best : ∀ b, key (slot i b) < key (slot i a) → R b = 0) :
    slot i a ∈ greedy F trial key := by
  have u : before F trial key (slot i a) ≤ LinearMap.ker (l.read i) := by
    apply before_le
    intro t p
    obtain ⟨j,b,rfl,q⟩ := h.prev _ _ _ p
    rw [LinearMap.mem_ker,h.read,l.projection]
    rcases q with m|rfl
    · rw [l.one m,mul_zero]
    exact mul_eq_zero_of_left (best _ p) _
  intro t
  have z : l.read i (trial (slot i a)) = 0 := u t
  rw [h.read,l.projection,l.self,mul_one] at z
  exact s z

end Ribbon
end NR15.Flag.Pf.Tag.Setting
