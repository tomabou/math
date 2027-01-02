import NR15.Tier.SvContain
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

theorem Local.slot (m : Local M L) (u : Radius.slot M i j ≠ 0) :
    i.1 ∈ L ∧ j.1 ∈ L := by
  refine ⟨m.sits _ i u,?_⟩
  by_contra h
  have g : M (letter F j) = 0 :=
    m.skip (Within.letter (show j.1 ∈ Lᶜ from h)) disjoint_compl_right
  exact u (by rw [Radius.slot,g,coef_zero])

theorem local_of_slots (q : ∀ i j, slot M i j ≠ 0 → i.1 ∈ L ∧ j.1 ∈ L) :
    Local M L := by
  constructor
  · intro p i h
    rw [expand_apply] at h
    obtain ⟨j,_,t⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (q i j (right_ne_zero_of_mul t)).1
  intro p r e
  apply coef_ext
  intro i
  rw [expand_apply,expand_apply]
  apply sum_congr rfl
  intro j _
  by_cases u : slot M i j = 0
  · rw [slot] at u; rw [u,mul_zero,mul_zero]
  rw [e j (q i j u).2]

def Slice (g : Spin B) (L : Set I) :=
  ∀ i j, slot (adj g) i j ≠ 0 → (i.1 ∈ L ↔ j.1 ∈ L)

theorem Slice.rev {g : Spin B} (r : Slice g L) : Slice g.reverse L := by
  intro i j e
  rw [mirror g] at e
  exact (r _ _ e).symm

theorem Interior.slice {g : Spin B} (u : Interior g L) : Slice g L := by
  intro i j e
  constructor
  · intro h
    by_contra k
    have a : j ≠ i := fun m => k (m.symm ▸ h)
    exact e (by rw [slot,u j k,coef_letter,ite_eq_right a])
  intro h
  by_contra k
  have a : j ≠ i := fun m => k (m ▸ h)
  exact e (by rw [slot,u.coords k,coef_letter,ite_eq_right a])

theorem Slice.flip (m : a ∈ L) : Slice (flipped a (F:=F)) L := by
  intro i j e
  rw [slot_flip] at e
  split at e
  next k =>
    by_cases u : j = opposite i
    · rw [u]; rfl
    exact False.elim (e (ite_eq_right u))
  by_cases u : j = i
  · rw [u]
  simp [u] at e

theorem Local.conj (h : Local M L) {g : Spin B} (r : Slice g L) :
    Local (Radius.shift g M) L := by
  apply local_of_slots
  intro i j e
  rw [shift,slot_comp] at e
  obtain ⟨k,_,a⟩ := exists_ne_zero_of_sum_ne_zero e
  have u := left_ne_zero_of_mul a
  rw [slot_comp] at u
  obtain ⟨l,_,b⟩ := exists_ne_zero_of_sum_ne_zero u
  obtain ⟨sk,sl⟩ := h.slot (right_ne_zero_of_mul b)
  exact ⟨(r i k (right_ne_zero_of_mul a)).mpr sk,(r.rev l j (left_ne_zero_of_mul b)).mp sl⟩

theorem Local.low (h : Local M L) : Local (lower M) L := by
  apply local_of_slots
  intro i j e
  rw [slot_lower] at e
  split at e
  · exact h.slot e
  contradiction

end NR15.Radius
