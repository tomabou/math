import NR15.Flag.OrderedField

/-! Regular arms and the number of exceptional arms of each color.
The ambient axis count has no contribution from outside the branch. -/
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

def ordinary (l : Legs A start hub o stem v arm) (order : J → ℕ) (s : N → ℤ)
    (E : Set N) (paint : J → ℤ) (i : J) :=
  ¬ Birth A start hub o stem v arm order i ∧
    ¬ special l order (zone F (shaded E s (paint i))) i

structure Certified (l : Legs A start hub o stem v arm)
    (s : N → ℤ) (E G : Set N) (paint : J → ℤ) : Prop where
  area : Segment o stem v hub arm s E G
  full : ∀ i ∈ G, axis F i ∈ span F (Set.range arm)
  grad : ∀ i, solid s (paint i) (arm i)
  safe : (direct o stem v start hub arm).NeutralFree A
  tint : ∀ r, Color l (zone F (shaded E s r)) (mask F (shaded E s r))

namespace Certified
variable (c : Certified l s E G paint)
include c

theorem arm_mem (i : J) : arm i ∈ V (paint i) :=
  shaded_iff.mpr ⟨c.area.local_arm _,c.grad i⟩

theorem one (h : ordinary l order s E paint i) :
    ∃ x, Simple l order (V (paint i)) i x :=
  (c.tint _).simple c.safe (c.arm_mem _) h.1 h.2

theorem bound [Fintype J] (inj : Function.Injective order) (r : ℤ) :
    #(univ.filter (fun i => paint i = r ∧ ¬ ordinary l order s E paint i)) ≤
      2 * count (shaded (E \ G) s r) := by
  have p := ((c.tint r).palette c.safe).exceptions inj univ
  refine le_trans (card_le_card ?_) (p.trans (Nat.mul_le_mul_left 2 (c.area.spare c.full r)))
  intro i m
  obtain ⟨x,e,d⟩ := mem_filter.mp m
  have u := c.arm_mem i
  rw [ordinary,e] at d
  rw [e] at u
  exact mem_filter.mpr ⟨x,u,by tauto⟩

theorem columns (order : J → ℕ) :
    ∃ u : J → N → F, ∀ i, ordinary l order s E paint i →
      Simple l order (V (paint i)) i (u i) := by
  have p (i) : ∃ x, ordinary l order s E paint i → Simple l order (V (paint i)) i x := by
    by_cases a : ordinary l order s E paint i
    · obtain ⟨x,m⟩ := c.one a
      exact ⟨_,fun _ => m⟩
    exact ⟨0,fun h => (a h).elim⟩
  exact Classical.axiomOfChoice p

end Certified
end NR15.Flag.Ordered
