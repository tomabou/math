import NR15.Tier.SvDegree

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}


theorem Bound.chain (h : Bound s t M d) (r : Bound t w M' e) :
    Bound s w (M'.comp M) (d+e) := by
  intro i j k
  rw [slot_comp] at k
  obtain ⟨u,_,l⟩ := exists_ne_zero_of_sum_ne_zero k
  have a := h _ _ (left_ne_zero_of_mul l)
  have b := r _ _ (right_ne_zero_of_mul l)
  omega

theorem Degree.chain (h : Degree s t M d N) (r : Degree t w M' e N') :
    Degree s w (M'.comp M) (d+e) (N'.comp N) := by
  refine ⟨h.bound.chain r.bound,?_⟩
  intro i j
  rw [slot_comp,slot_comp]
  by_cases x : phase w i = phase s j + (d+e)
  · rw [ite_eq_left x]
    apply sum_congr rfl
    intro u _
    rw [h.tight,r.tight]
    by_cases l : slot M u j = 0
    · simp [l]
    by_cases a : slot M' i u = 0
    · simp [a]
    have := h.bound _ _ l
    have := r.bound _ _ a
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  rw [ite_eq_right x]
  apply sum_eq_zero
  intro k _
  by_cases y : slot N k j = 0
  · simp [y]
  apply mul_eq_zero.mpr
  right
  by_contra z
  have := h.line y
  have := r.line z
  omega

theorem Degree.unique (h : Degree s t M d N) (k : Degree s t M d N') : N = N' :=
  slots_ext fun i j => (h.tight i j).trans (k.tight i j).symm

theorem Degree.compare (h : Degree s t M d N) (g : N ≠ 0)
    (u : Bound s t M e) : d ≤ e := by
  by_contra! k
  apply g
  apply slots_ext
  intro i j
  rw [slot_zero,h.tight]
  split
  · by_contra l
    have := u _ _ l
    omega
  rfl

theorem Degree.shift (h : Degree s s M d N) (g : Spin B) (g' : Spin E)
    (u : Degree s t (adj g) 0 (adj g'))
    (v : Degree t s (adj g.reverse) 0 (adj g'.reverse)) :
    Degree t t (Radius.shift g M) d (Radius.shift g' N) := by
  have k := (v.chain h).chain u
  rw [zero_add,add_zero] at k
  exact k

end NR15.Radius
