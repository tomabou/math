import NR15.Flag.GateSlice

/-! A surviving representative determines the correction even for
a new, independent contact signature. -/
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

local notation "G" => gate A start hub o stem v arm order
local notation "P" => upper A start hub o stem v arm order

structure Anchor (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (order : J → ℕ) (i j : J) (b : F) : Prop where
  old : Earliest (gate A start hub o stem v arm order i).initial arm order (prior order i) j
  live : arm j ∉ upper A start hub o stem v arm order i
  nonzero : b ≠ 0
  member : arm i + b • arm j ∈ upper A start hub o stem v arm order i

theorem correct
    (g : (direct o stem v start hub arm).NeutralFree A)
    (e : Earliest (G i).initial arm order (prior order i) j)
    (live : arm j ∉ P i) (w : arm i ∉ P i) :
    ∃ b : F, Anchor A start hub o stem v arm order i j b := by
  obtain ⟨c,m⟩ := on_line g (reached _ _ _ _ _ _ _ (insert i (prior order i)))
    (Set.mem_insert_of_mem _ e.old) live (Set.mem_insert _ _)
  have h : c ≠ 0 := by
    intro a
    apply w
    simpa [a] using! m
  exact ⟨-c,e,live,neg_ne_zero.mpr h,by rwa [neg_smul,← sub_eq_add_neg]⟩

namespace Anchor
variable (r : Anchor A start hub o stem v arm order i j b)
include r

theorem normalized (l : Legs A start hub o stem v arm) :
    l.read i (arm i + b • arm j) = 1 := by
  rw [map_add,l.self,map_smul,l.one (order:=order) r.old.old,smul_zero,add_zero]

theorem span (l : Legs A start hub o stem v arm) :
    advance (l.slice order i) (arm i) b (arm j) = P i := by
  apply le_antisymm
  · refine sup_le inf_le_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact r.member
  intro x h
  let t := l.read i x
  refine Submodule.mem_sup.mpr
    ⟨x - t • (arm i + b • arm j),⟨(P i).sub_mem h ((P i).smul_mem t r.member),?_⟩,
    _,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,sub_add_cancel _ _⟩
  change l.read i (x - t • (arm i + b • arm j)) = 0
  unfold t
  rw [map_sub,map_smul,r.normalized l,smul_eq_mul,mul_one,sub_self]

theorem particular (l : Legs A start hub o stem v arm) :
    Uniform o stem v start hub A (l.slice order i) (arm i) (arm j) b := by
  constructor
  intro a
  constructor
  · exact (P i).sub_mem (reached _ _ _ _ _ _ _ _ i (Set.mem_insert _ _) a)
      ((P i).smul_mem _ r.member)
  change l.read i (_ - _ • _) = 0
  rw [map_sub,map_smul,r.normalized l,l.projection,l.self,
    smul_eq_mul,sub_self]

end Anchor
end NR15.Flag.Pf.Tag.Setting
