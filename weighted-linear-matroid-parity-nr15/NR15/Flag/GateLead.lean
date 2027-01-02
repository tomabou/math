import NR15.Flag.GateExcess

/-! Unless the current arm is itself a new representative, it can
always be corrected with the earliest visible older column. -/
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
local notation "B" => Birth A start hub o stem v arm order

theorem representative
    (g : (direct o stem v start hub arm).NeutralFree A)
    (r : ¬ B i) (v₀ : arm i ∉ P i) :
    ∃ j b, Anchor A start hub o stem v arm order i j b := by
  have not_all : ¬ ∀ j ∈ prior order i, arm j ∈ P i := fun e => r ⟨v₀,e⟩
  push Not at not_all
  obtain ⟨k,w,n⟩ := not_all
  have le : (G i).initial ≤ P i := below (Set.subset_insert _ _)
  obtain ⟨j,e⟩ := earliest (order:=order)
    (show ∃ j ∈ prior order i, arm j ∉ (G i).initial from ⟨k,w,fun y => n (le y)⟩)
  refine ⟨j,correct g e ?_ v₀⟩
  obtain ⟨c,t⟩ := on_line g (G i).earlier e.old e.live w
  intro b
  apply n
  simpa using (P i).add_mem (le t) ((P i).smul_mem c b)

structure Color (l : Legs A start hub o stem v arm)
    (V : Submodule F (N → F)) (project : (N → F) →ₗ[F] (N → F)) : Prop where
  fixed : ∀ x, x ∈ V ↔ project x = x
  off : ∀ i, arm i ∉ V → project (arm i) = 0
  read : ∀ i, arm i ∈ V → ∀ x, l.read i (project x) = l.read i x
  mono : ∀ i (a : Choice o), let y := Heavy.update A start hub (used stem v a) (arm i)
    project y = y ∨ project y = 0

namespace Color
variable {V : Submodule F (N → F)} {l : Legs A start hub o stem v arm}
  {project : (N → F) →ₗ[F] (N → F)}
  (c : Color l V project)

include c
theorem survives (h : arm i ∈ V) {a : Choice o}
    (b : Heavy.slope A start hub (used stem v a) ≠ 0) :
    Heavy.update A start hub (used stem v a) (arm i) ∈ V := by
  refine (c.fixed _).mpr ((c.mono i a).resolve_right ?_)
  intro u
  have t := c.read i h (Heavy.update A start hub (used stem v a) (arm i))
  rw [u,map_zero,l.projection,l.self,mul_one] at t
  exact b t.symm

theorem palette (g : (direct o stem v start hub arm).NeutralFree A) :
    Palette l order V := by
  constructor
  intro i h
  obtain ⟨a,r⟩ := g.possible
  refine ⟨_,reached _ _ _ _ _ _ _ _ i (Set.mem_insert _ _) a,c.survives h r,?_⟩
  rw [l.projection,l.self,mul_one]
  exact r

theorem closed (i : J) : P i ≤ (P i).comap project := by
  apply covers.le
  intro j h a
  rw [Submodule.mem_comap]
  rcases c.mono j a with e|e
  · rw [e]
    exact reached _ _ _ _ _ _ _ _ j h a
  rw [e]
  exact (P i).zero_mem

theorem same (a : Anchor A start hub o stem v arm order i j b)
    (e : arm i ∈ V) : arm j ∈ V := by
  by_contra n
  have x := (c.closed i) a.member
  rw [Submodule.mem_comap,map_add,map_smul,(c.fixed _).mp e,c.off j n,smul_zero,add_zero] at x
  apply a.live
  have w := (P i).sub_mem a.member x
  rw [add_sub_cancel_left] at w
  simpa only [inv_smul_smul₀ a.nonzero] using (P i).smul_mem b⁻¹ w

end Color
end NR15.Flag.Pf.Tag.Setting
