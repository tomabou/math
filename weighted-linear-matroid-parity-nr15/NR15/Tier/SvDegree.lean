import NR15.Tier.SvRaise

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


def phase (s : I → ℤ) (i : Dir I) := if i.2 then s i.1 else -s i.1

def slot (M : Endo) (i j : Dir I) := coef (M (letter F j)) i

theorem slots_ext (w : ∀ i j, slot M i j = slot N i j) : M = N := by
  apply LinearMap.ext
  intro p
  apply coef_ext
  intro i
  rw [expand_apply,expand_apply]
  exact sum_congr rfl (fun j _ => congrArg (coef p j * ·) (w i j))

theorem slot_comp (M N : Endo) (i j : Dir I) :
    slot (M.comp N) i j = ∑ k, slot N k j * slot M i k := expand_apply M (N (letter F j)) i

theorem slot_add (M N : Endo) (i j : Dir I) :
    slot (M+N) i j = slot M i j + slot N i j := coef_add _ _ _

@[simp] theorem slot_zero (i j : Dir I) : slot (0:Endo) i j = 0 := coef_zero _

def Bound (s t : I → ℤ) (M : Endo) (d : ℤ) :=
  ∀ i j, slot M i j ≠ 0 → phase t i ≤ phase s j + d

structure Degree (s t : I → ℤ) (M : Endo) (d : ℤ) (N : Endo) : Prop where
  bound : Bound s t M d
  tight : ∀ i j, slot N i j = if phase t i = phase s j + d then slot M i j else 0

theorem Degree.line (h : Degree s t M d N) (k : slot N i j ≠ 0) :
    phase t i = phase s j + d := by
  by_contra e
  exact k ((h.tight _ _).trans (ite_eq_right e))

theorem Degree.same (h : Degree s t M d N) (k : slot N i j ≠ 0) :
    slot M i j ≠ 0 := by
  have l := h.line k
  rw [h.tight,ite_eq_left l] at k
  exact k

theorem Degree.weaken (h : Degree s t M d N) (v : d < e) : Degree s t M e 0 := by
  refine ⟨fun i j k => (h.bound i j k).trans (by omega),?_⟩
  intro i j
  rw [slot_zero]
  split
  next u => exact Eq.symm (not_ne_iff.mp (fun k => by have := h.bound i j k;omega))
  rfl

theorem Degree.sum (h : Degree s t M d N) (k : Degree s t M' d N') :
    Degree s t (M+M') d (N+N') := by
  constructor
  · intro i j m
    by_cases q : slot M i j ≠ 0
    · exact h.bound _ _ q
    rw [slot_add,not_ne_iff.mp q,zero_add] at m
    exact k.bound _ _ m
  intro i j
  rw [slot_add,slot_add,h.tight,k.tight]
  split <;> simp

end NR15.Radius
