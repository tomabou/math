import NR15.Tier.Owner

/-!
One private-row elimination pass. Reading every original column
through the same linear map produces the program's residual, including
zeroed representatives. This allows arbitrary priority ties.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 NR15.Tier.Stream Matrix Finset
variable {F I : Type} [Field F] [DecidableEq F] {n : ℕ} {X : Grid F} {a : Mem ℕ}
  {z : I → ℕ}

def column (X : Grid F) (z : I → ℕ) (i : Fin n) (k : I) := X i.val (z k)
def priority (w : Mem ℤ) (i : Fin n) := w i.val

structure Separate (n : ℕ) (X : Grid F) (a : Mem ℕ) (z : I → ℕ) : Prop where
  covers : ∀ i : Fin n, active X a i.val = true → ∃ k, z k = a i.val
  privateRow : ∀ i j : Fin n, active X a i.val = true →
    X j.val (a i.val) ≠ 0 → a j.val = a i.val

variable (w : Mem ℤ)

abbrev P (X : Grid F) (a : Mem ℕ) (w : Mem ℤ) (n : ℕ) := ↥(ids n (picked X a w n))

theorem is_picked (j : P X a w n) : picked X a w n j.val.val = true :=
  (mem_ids _ _).mp j.property

theorem same (i j : P X a w n) (e : a i.val.val = a j.val.val) : i = j :=
  Subtype.ext (Fin.ext (unique (is_picked w i) (is_picked w j) e))

namespace Separate
variable (h : Separate n X a z)

def coord (j : P X a w n) :=
  Classical.choose (h.covers j.val (selected (is_picked w j)).1)

theorem coord_eq (j : P X a w n) : z (h.coord w j) = a j.val.val :=
  Classical.choose_spec (h.covers j.val (selected (is_picked w j)).1)

include h in
theorem hit (j : P X a w n) (i : Fin n) (e : X i.val (a j.val.val) ≠ 0) :
    active X a i.val = true ∧ a i.val = a j.val.val := by
  have p := (selected (is_picked w j)).1
  have u := h.privateRow j.val i p e
  exact ⟨(active_iff _ _ _).mpr (by rw [u]; exact ⟨((active_iff _ _ _).mp p).1,e⟩),u⟩

include h in
theorem independent : LinearIndependent F (column X z ∘ (Subtype.val : P X a w n → Fin n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c e j
  have g := congrFun e (h.coord w j)
  simp only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,column,h.coord_eq,Pi.zero_apply] at g
  rw [sum_eq_single j] at g
  · have r := (active_iff _ _ _).mp (selected (is_picked w j)).1
    exact (smul_eq_zero.mp g).resolve_right r.2
  · intro k _ ne
    have m : X k.val.val (a j.val.val) = 0 := by
      by_contra r
      exact ne (same w k j (h.hit w j k.val r).2)
    rw [m,smul_zero]
  · simp

def correction : (I → F) →ₗ[F] (I → F) :=
  ∑ j : P X a w n,
    (LinearMap.proj (h.coord w j)).smulRight
      ((X j.val.val (a j.val.val))⁻¹ • column X z j.val)

def project := LinearMap.id - h.correction w

theorem action (v : I → F) :
    h.correction w v =
      ∑ j : P X a w n, (v (h.coord w j) / X j.val.val (a j.val.val)) • column X z j.val := by
  simp only [correction,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,smul_smul,div_eq_mul_inv]

theorem correction_inactive (i : Fin n) (r : ¬active X a i.val = true) :
    h.correction w (column X z i) = 0 := by
  rw [h.action]
  apply sum_eq_zero
  intro j _
  have e : X i.val (a j.val.val) = 0 := by by_contra m; exact r (h.hit w j i m).1
  simp [column,h.coord_eq,e]

theorem correction_active (i : Fin n) (j : P X a w n)
    (e : a j.val.val = a i.val) :
    h.correction w (column X z i) =
      (X i.val (a i.val) / X j.val.val (a i.val)) • column X z j.val := by
  rw [h.action,sum_eq_single j]
  · simp only [column,h.coord_eq,e]
  · intro k _ ne
    have m : X i.val (a k.val.val) = 0 := by
      by_contra v
      exact ne (same w k j ((h.hit w k i v).2.symm.trans e.symm))
    simp [column,h.coord_eq,m]
  · simp

theorem kill (j : P X a w n) : h.project w (column X z j.val) = 0 := by
  have p := (selected (is_picked w j)).1
  rw [project,LinearMap.sub_apply,LinearMap.id_apply,h.correction_active w j.val j rfl,
    div_self ((active_iff _ _ _).mp p).2,one_smul,sub_self]

theorem projection :
    h.project w ∘ (column X z : Fin n → I → F) = column (reduced X a w n) z := by
  funext i
  rw [Function.comp_apply,project,LinearMap.sub_apply,LinearMap.id_apply]
  by_cases r : active X a i.val = true
  · obtain ⟨t,e,p,_⟩ := assigned w i.isLt r
    let j : P X a w n := ⟨⟨pivot X a w n i.val,t⟩,(mem_ids _ _).mpr p⟩
    rw [h.correction_active w i j e]
    funext k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,column,reduced,r,ite_true,factor,j]
  · rw [h.correction_inactive w i r,sub_zero]
    funext k
    simp only [column,reduced,ite_eq_right r]

end Separate
end NR15.Tier.Trim
