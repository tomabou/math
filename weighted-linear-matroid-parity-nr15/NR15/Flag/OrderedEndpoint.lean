import NR15.Flag.OrderedDirect
import NR15.Flag.OrderedCoord
import NR15.Flag.GatePhase

/-! Reducing the two endpoint cases to contact with a single
grade; an interior case covers all other active adjustments. -/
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
    {paint : J → ℤ} {a₁ : Choice o}
local notation "V" => fun r => zone F (shaded E s r)
local notation "D" => special l order

open NR15.Tier
variable {I K : Type} [LinearOrder K] {trial : I → N → F}
  {key : I → K} {slot : J → Choice o → I} {cols : J → N → F} {B : Type} {w : B → N → F} {src : B → I} {rank : B → ℕ} {ord : I → I → Prop}
  {pos : J → B} {side : J → Choice o}
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

local notation "Q" => gate A start hub o stem v arm order
local notation "P" => fun i => high F w rank (pos i)

variable {b₁ b₂ : F}

variable (h : Focused l order trial slot ord src w rank pos side)
  (c : Certified l s E G paint)
  (f : Adjustment l i (high F w rank (pos i)) (w (pos i)) x b₁)
  (d : Settles l w rank pos i)
  (leg : Coordinate l)
local notation "M" => advance (P i) (arm i) b₁ x

namespace Focused
include h f
theorem avoid (r : l.read i y = 0) (m : y ∈ M) : y ∈ P i := by
  obtain ⟨u,w,_,q,e⟩ := mem_sup.mp m
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp q
  have a : l.read i u = 0 := h.clear i w
  rw [← e,map_add,a,map_smul,map_add,l.self,map_smul,f.clear,smul_zero,
    add_zero,smul_eq_mul,mul_one,zero_add] at r
  rw [r,zero_smul,add_zero] at e
  exact e ▸ w

theorem persists : arm i ∉ M := by
  have a : arm i + b₁ • x ∈ M :=
    mem_sup_right (subset_span (Set.mem_singleton _))
  intro e
  have t := (M).sub_mem a e
  rw [add_sub_cancel_left] at t
  apply f.visible
  exact h.avoid f f.clear (by simpa only [inv_smul_smul₀ f.active] using (M).smul_mem b₁⁻¹ t)

include d
theorem closed :
    covers A start hub o stem v arm (insert i (prior order i)) M := by
  intro j a u
  rcases Set.mem_insert_iff.mp a with rfl|t
  · exact finished f d u
  exact mem_sup_left (h.prev_le _ (reached _ _ _ _ _ _ _ (prior order i) j t u))

include c leg
theorem to_hub (a : axis F hub ∉ P i) :
    Leads (P i) x (axis F hub) := by
  have s : axis F hub ∉ M := fun v => a (h.avoid f (leg.hub i) v)
  have p := aligned_hub c.safe (h.closed f d) (Set.mem_insert _ _) (h.persists f) s
  have q : Leads M (arm i) x :=
    ⟨-b₁,neg_ne_zero.mpr f.active,by
      rw [neg_smul,sub_neg_eq_add]
      exact mem_sup_right (subset_span (Set.mem_singleton _))⟩
  obtain ⟨b,u,t⟩ := q.flip.trans p
  exact ⟨_,u,h.avoid f (by simp only [map_sub,f.clear,map_smul,leg.hub,smul_zero,sub_zero]) t⟩

omit leg in
theorem off (a : start (arm i) = 0) :
    start (axis F hub) = 0 ∧ ∀ j ∈ prior order i, start (arm j) = 0 := by
  obtain ⟨u,t⟩ := start_quiet c.safe (h.closed f d)
    (Set.mem_insert _ _) a (h.persists f)
  exact ⟨u,fun j m => t j (Set.mem_insert_of_mem _ m)⟩

end Focused
end NR15.Flag.Ordered

