import NR53.PoolNamed

/-! Private incidence vectors place a unit on the pin of each selected child. Distinct pins act independently. These vectors are specification objects and are not stored by the algorithm. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Skew Wedge Wedge.Recover Substitute.Pool
variable {F : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {a : V → Fin N} {A : Form F (Fin N → F)}
  {i j : V} {g : ℕ}

open scoped Classical

def mark (F : Type) [Field F] (a : V → Fin N) (g : ℕ) : V × Bool → F :=
  if h : ∃ i, (a i).val = g then axis F (h.choose,false) else 0

variable (F) in
theorem hit (p : Function.Injective a) (i : V) : mark F a (a i).val = axis F (i,false) := by
  have u : ∃ j, (a j).val = (a i).val := ⟨i,rfl⟩
  rw [mark,dite_eq_left u,p (Fin.ext u.choose_spec)]

variable (F) in
theorem miss (p : ∀ i, (a i).val ≠ g) : mark F a g = 0 := by
  rw [mark,dite_eq_right (not_exists.mpr p)]

def column (c : Channels F IDs V N) (i : Fin N) : Body F (Fin N) V :=
  (axis F i,mark F c.pin i.val)

theorem blank (a : V → Fin N) (j k : ℕ) :
    (matrixForm (Cofactor.slots_alt (fun _ : V => (1:F)))).val
        (mark F a j) (mark F a k) = 0 := by
  unfold mark
  split_ifs <;> simp [matrix_at,Cofactor.slots]

theorem contact (A : Form F (Fin N → F)) (c : Channels F IDs V N) (i j : Fin N) :
    (cross A).val (column c i) (column c j) = A.val (axis F i) (axis F j) := by
  change (matrixForm (Cofactor.slots_alt (fun _ : V => (1:F)))).val
    (mark F c.pin i.val) (mark F c.pin j.val) + _ = _
  rw [blank,zero_add]
  rfl

theorem scalar (A : Form F (Fin N → F)) (p : Function.Injective c.pin)
    (i : V) (j : Fin N) :
    (cross A).val (token F (Fin N) i) (column c j) =
      if (c.pin i).val = j.val then -1 else 0 := by
  change (matrixForm (Cofactor.slots_alt (fun _ : V => (1:F)))).val
    (axis F (i,true)) (mark F c.pin j.val) + A.val 0 (axis F j) = _
  rw [map_zero,LinearMap.zero_apply,add_zero]
  unfold mark
  split
  · rename_i h
    have e : (c.pin i).val = j.val ↔ i = h.choose := by
      exact ⟨fun t => p (Fin.ext (t.trans h.choose_spec.symm)),
        fun t => (congrArg (fun k => (c.pin k).val) t).trans h.choose_spec⟩
    rw [matrix_at]
    simp [Cofactor.slots,e]
  rename_i h
  rw [map_zero,ite_eq_right (fun t => h ⟨i,t⟩)]

theorem pair_zero (A : Form F (Fin N → F)) (i j : V) :
    (cross A).val (token F (Fin N) i) (token F (Fin N) j) = 0 := by
  change (matrixForm (Cofactor.slots_alt (fun _ : V => (1:F)))).val
    (axis F (i,true)) (axis F (j,true)) + A.val 0 0 = 0
  simp [matrix_at,Cofactor.slots]

end NR53.Recovery.Pins
