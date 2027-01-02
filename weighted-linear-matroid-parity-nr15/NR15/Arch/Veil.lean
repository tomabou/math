import NR15.Contact.Reindex
import NR53.TieLabBlockExtend
import NR53.RepairContact
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Arch

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix NR15.Contact
open NR53.Repair NR53.Repair.Actual.Forest
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l d : ℕ}
  {A C V U : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {Z Y : Set (Fin n)} 
  {e : Fin m ↪ Fin n} {s : Fin n → Bool}

variable {D : Matrix (Fin m) (Fin m) F} {c : Mem F} {g : Mem ℕ} {j : Fin m}

def veil (m : ℕ) (c : Mem F) : Matrix (Fin m) (Fin m) F :=
  Matrix.diagonal fun i => if c i.val = 0 then 1 else 0

def trim (e : Fin m ↪ Fin n) (c : Mem F) (C : Matrix (Fin n) (Fin n) F) :=
  transport (veil m c) (C.submatrix e e)

theorem reading (e : Fin m ↪ Fin n) (c : Mem F) (C : Matrix (Fin n) (Fin n) F)
    (i j : Fin m) : trim e c C i j =
    if c i.val = 0 then if c j.val = 0 then C (e i) (e j) else 0 else 0 := by
  by_cases a : c i.val = 0 <;> by_cases b : c j.val = 0 <;>
    simp [trim,veil,transport,Matrix.diagonal_mul,Matrix.mul_diagonal,a,b]

theorem trim_eq (w : Copy C D e c g d s) : trim e c C = D := by
  ext i j
  exact (reading _ _ _ _ _).trans (w.entry _ _).symm

theorem under (u : Block Z U) (x : ∀ i ∈ Z, ∃ j, e j = i ∧ c j.val = 0) :
    U.submatrix e e * veil m c = veil m c * U.submatrix e e := by
  ext i j
  rw [veil,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.submatrix_apply]
  by_cases a : U (e i) (e j) = 0
  · rw [a,mul_zero,zero_mul]
  rcases u.side a with r|⟨r,t⟩
  · obtain rfl := e.injective r
    exact mul_comm _ _
  obtain ⟨i',p,q⟩ := x _ r
  obtain ⟨j',l,o⟩ := x _ t
  rw [e.injective p] at q
  rw [e.injective l] at o
  simp only [q,o,↓reduceIte,mul_one,one_mul]

theorem image [NeZero n] [NeZero m] (w : Copy C D e c g d s) (u : Block Z U) (r : IsUnit U)
    (x : ∀ i ∈ Z, ∃ j, e j = i ∧ c j.val = 0) :
    transport (U.submatrix e e) (trim e c (transport U⁻¹ C)) = D := by
  have b : Block (Set.range e) U := by
    intro i j a
    have z : Z ⊆ Set.range e := by
      intro i h
      obtain ⟨k,p,_⟩ := x _ h
      exact ⟨_,p⟩
    exact ⟨z (u _ _ a).1,z (u _ _ a).2⟩
  rw [trim,transport_comp,under u x,← transport_comp,← b.congruent,transport_comp,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp r),transport_one]
  exact trim_eq w


end NR15.Arch
