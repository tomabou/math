import NR15.Flag.OrderedRestrict

/-! No property of the elimination data structure is needed
to classify an active correction by price. -/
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

variable [Finite B] (mono_t : ∀ t, mono s (trial t))

namespace Focused
include h c f mono_t
theorem source_mask (u : paint i ≠ r) :
    mask F (shaded Set.univ s r) x ∈ P i := by
  let φ := mask F (shaded Set.univ s r)
  have off (v) (a : solid s (paint i) v) : φ v = 0 :=
    mask_off fun j n w => u ((a j n).symm.trans w.2)
  have t := (h.main.leading (pos i)).trans f.works
  rw [h.first,h.read] at t
  obtain ⟨b,m,e⟩ := t
  have q := (c.tint _).survives (c.arm_mem i) (h.succ i)
  have a := h.project mono_t i r e
  rw [mem_comap,map_sub,off _ (shaded_iff.mp q).2,map_smul,map_add,off _ (c.grad i),
    map_smul,zero_add,zero_sub,neg_mem_iff] at a
  simpa only [inv_smul_smul₀ m,inv_smul_smul₀ f.active] using
    (P i).smul_mem b₁⁻¹ ((P i).smul_mem b⁻¹ a)

include d leg
theorem hub_price (a : axis F hub ∉ P i) : paint i = s hub := by
  by_contra u
  obtain ⟨b,g,t⟩ := h.to_hub c f d leg a
  have p := h.project mono_t i (s hub) t
  rw [mem_comap,map_sub,map_smul,mask_axis,ite_eq_left
    (show hub ∈ shaded Set.univ s (s hub) from ⟨Set.mem_univ _,rfl⟩)] at p
  have q := (P i).sub_mem (h.source_mask c f mono_t u) p
  rw [sub_sub_cancel] at q
  exact a (by simpa only [inv_smul_smul₀ g] using (P i).smul_mem b⁻¹ q)

theorem classify (p : Wedge.Priced 0 s 0 (-t) start start) :
    paint i = t ∨ paint i = s hub ∨
      axis F hub ∈ P i ∧ start (axis F hub) = 0 ∧
        ∀ j ∈ prior order i, start (arm j) = 0 := by
  by_cases m : start (arm i) = 0
  · by_cases a : axis F hub ∈ P i
    · exact Or.inr (Or.inr ⟨a,h.off c f d m⟩)
    exact Or.inr (Or.inl (h.hub_price c f d leg mono_t a))
  exact Or.inl (contact_price p (c.grad i) m)

end Focused
end NR15.Flag.Ordered

