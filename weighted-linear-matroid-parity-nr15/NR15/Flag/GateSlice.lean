import NR15.Flag.GateSwitch

/-! The output slice just before a heavy coordinate is introduced.
One may include all new directions with zero projection to that
coordinate. No assumption about the contact rank is used. -/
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

structure Legs (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) where
  read : J → Dual F (N → F)
  self : ∀ i, read i (arm i) = 1
  other : ∀ i j, j ≠ i → read i (arm j) = 0
  projection : ∀ i j (a : Choice o),
    read i (Heavy.update A start hub (used stem v a) (arm j)) =
    Heavy.slope A start hub (used stem v a) * read i (arm j)

theorem legs (g : Heavy.Arms o p stem v arm) :
    Nonempty (Legs A start (stem p) o stem v arm) := by
  choose f h s r q n using g
  refine ⟨⟨f,q,n,?_⟩⟩
  intro i j a
  unfold used
  exact Heavy.project _ _ _ _ _ _ (h i) (Heavy.kills (s i) (r i) a)

def upper (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (order : J → ℕ) (i : J) :=
  outputs A start hub o stem v arm (insert i (prior order i))

namespace Legs
variable (l : Legs A start hub o stem v arm)

local notation "G" => gate A start hub o stem v arm order
local notation "P" => upper A start hub o stem v arm order

def slice (order : J → ℕ) (i : J) := upper A start hub o stem v arm order i ⊓ LinearMap.ker (l.read i)

theorem forward : (G i).initial ≤ l.slice order i := by
  apply le_inf (below (Set.subset_insert _ _))
  apply covers.le
  intro j h a
  rw [LinearMap.mem_ker,l.projection,l.other _ _ (ne_of_apply_ne order
    (show order j ≠ order i from (show order j < order i from h).ne)),mul_zero]

theorem before (h : order i < order j) : P i ≤ l.slice order j :=
  (below (extend_prior h)).trans l.forward

theorem one (h : order j < order i) : l.read i (arm j) = 0 :=
  l.other _ _ (ne_of_apply_ne order h.ne)

theorem fresh (a : order j < order i) (d : order k < order i) :
    arm i ∉ l.slice order i ⊔ Submodule.span F {arm j,arm k} := by
  have r : Submodule.span F {arm j,arm k} ≤ LinearMap.ker (l.read i) := by
    apply Submodule.span_le.mpr
    rintro x h
    change l.read i x = 0
    rcases Set.mem_insert_iff.mp h with rfl|e
    · exact l.one a
    rw [Set.mem_singleton_iff.mp e]
    exact l.one d
  have b : l.slice order i ⊔ Submodule.span F {arm j,arm k} ≤ LinearMap.ker (l.read i) :=
    sup_le inf_le_right r
  exact fun h => one_ne_zero ((l.self i).symm.trans (b h))

end Legs
end NR15.Flag.Pf.Tag.Setting
