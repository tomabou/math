import NR53.SpinColumn
import NR53.ProfileProgram

/-! P.15. Every completed auxiliary pair has zero first coordinate in a kernel vector. Restriction and extension are inverse on the kernels. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
section
open Matrix Finset Skew Wedge Wedge.Spin Elim Elim.Priced.Leading
variable {F I J H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype H] {k n t : ℕ}

abbrev Frame (H J : Type) := H ⊕ J ⊕ J

def addPairs (D : Matrix H H F) (C : Matrix J H F) : Matrix (Frame H J) (Frame H J) F :=
  Matrix.fromBlocks D (Matrix.of fun i => Sum.elim (fun j => -C j i) (fun _ => 0))
    (Matrix.of (Sum.elim (fun j i => C j i) (fun _ _ => 0))) (Matrix.fromBlocks 0 1 (-1) 0)

def prolong (C : Matrix J H F) (x : H → F) : Frame H J → F :=
  Sum.elim x (Sum.elim 0 (-(C *ᵥ x)))

theorem kernel (D : Matrix H H F) (C : Matrix J H F) (x : Frame H J → F) :
    addPairs D C *ᵥ x = 0 ↔
      D *ᵥ (x ∘ Sum.inl) = 0 ∧ x = prolong C (x ∘ Sum.inl) := by
  let a := x ∘ Sum.inl
  let b := fun i : J => x (.inr (.inl i))
  let c := fun i : J => x (.inr (.inr i))
  have t (i : H) : (addPairs D C *ᵥ x) (.inl i) =
      (D *ᵥ a) i + ∑ j, -C j i * b j := by
    simp [addPairs,mulVec,dotProduct,Fintype.sum_sum_type,a,b]
  have u (j : J) : (addPairs D C *ᵥ x) (.inr (.inl j)) = (C *ᵥ a) j + c j := by
    simp [addPairs,mulVec,dotProduct,Fintype.sum_sum_type,a,c,one_apply,ite_mul]
  have v (j : J) : (addPairs D C *ᵥ x) (.inr (.inr j)) = -b j := by
    simp [addPairs,mulVec,dotProduct,Fintype.sum_sum_type,b,one_apply,ite_mul]
  constructor
  · intro g
    have z (j : J) : b j = 0 := neg_eq_zero.mp ((v j).symm.trans (congrFun g _))
    constructor
    · ext i
      simpa only [g,z,mul_zero,sum_const_zero,add_zero,Pi.zero_apply,a] using (t i).symm
    · ext (i|j|j)
      · rfl
      · exact z j
      · exact eq_neg_of_add_eq_zero_right ((u j).symm.trans (congrFun g _))
  · rintro ⟨g,r⟩
    have z (j : J) : b j = 0 := congrFun r (.inr (.inl j))
    have w (j : J) : c j = - (C *ᵥ a) j := congrFun r (.inr (.inr j))
    ext (i|j|j)
    · rw [t,show D *ᵥ a = 0 from g]; simp [z]
    · rw [u,w,add_neg_cancel]; rfl
    · rw [v,z,neg_zero]; rfl

/-! Read the restriction of a prefix kernel vector. Completed auxiliary pairs cannot account for nonvanishing. -/
theorem restrict {x : H → F} {R : Grid F} {D : Matrix H H F} (C : Matrix J H F)
    (e : Frame H J ≃ Fin k)
    (u : (block k k R).submatrix e e = addPairs D C)
    (h : D *ᵥ x = 0) (w : x ≠ 0)
    (t : k ≤ n) (r : Result F) (a : Computed n R r) :
    let y := fun i : H => r.2 k (e (.inl i)).val
    D *ᵥ y = 0 ∧ y ≠ 0 := by
  classical
  have d : ¬ Regular (block k k R) := by
    intro g
    have b : Regular (addPairs D C) := regular_iff.mpr
      (u ▸ (Matrix.isUnit_submatrix_equiv e e).mpr (regular_iff.mp g))
    have v : addPairs D C *ᵥ prolong C x = 0 := (kernel _ _ _).mpr ⟨h,rfl⟩
    exact w (funext fun i => congrFun (b _ v) (.inl i))
  obtain ⟨m,q⟩ := (a k t).2 ((a k t).1.mpr d)
  let y := fun i : Fin k => r.2 k i.val
  have v : addPairs D C *ᵥ (y ∘ e) = 0 := by
    rw [← u]
    ext i
    exact (Equiv.sum_comp e (fun j => block k k R (e i) j * y j)).trans (congrFun m (e i))
  obtain ⟨b,l⟩ := (kernel _ _ _).mp v
  refine ⟨b,fun z => q ?_⟩
  change (y ∘ e) ∘ Sum.inl = 0 at z
  rw [z] at l
  have e0 : prolong C 0 = 0 := by ext (i|i|i) <;> simp [prolong]
  rw [e0] at l
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact congrFun l i

end

/-! Packed chain schedule for P.15. Slots are real coordinates or the first and second slots of an auxiliary pair. -/
section
open Module Matrix Finset Skew Wedge Wedge.Spin Elim Elim.Priced.Leading
variable {F I J H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype H] {k n t : ℕ}

abbrev Book (F : Type) := (ℕ × ℕ) × (Mem ℕ × Mem ℕ × Mem ℕ) × Grid F × Grid F

namespace Book
variable (x : Book F)
abbrev d := x.1.1
abbrev width := x.1.2
abbrev tag := x.2.1.1
abbrev label := x.2.1.2.1
abbrev loc := x.2.1.2.2
abbrev contact := x.2.2.1
abbrev column := x.2.2.2

def entry (i j : ℕ) :=
  if x.tag i = 0 then
    if x.tag j = 0 then x.contact i (x.label j)
    else if x.tag j = 1 then 0 - x.column j (x.label i) else 0
  else if x.tag i = 1 then
    if x.tag j = 0 then x.column i (x.label j)
    else if x.tag j = 2 then (if i+1=j then 1 else 0) else 0
  else if x.tag j = 1 then (if j+1=i then 0-1 else 0) else 0

def matrix := rectangle x.d x.d x.entry

variable [DecidableEq F]
def kernels := answer x.d x.matrix
def parts := rectangle x.d x.d (fun i j =>
  if x.tag j = 0 then (if j < i+1 then x.kernels.2 (i+1) j else 0) else 0)
def images := wide ((x.d,x.d),x.parts,x.contact) x.width
def result := rectangle x.d x.width (fun i j =>
  if x.loc j < i+1 then x.kernels.2 (i+1) (x.loc j)
  else x.kernels.2 (i+1) i * x.column i j + x.images i j)

end Book

abbrev Sites (X : List I) (J : Type) := Frame (Option (Chosen X)) J

structure Chain (x : Book F) (A : Form F (I → F)) (X : List I)
    (f : Dual F (I → F)) (ref : I → Fin x.width)
    (e : Sites X J ≃ Fin (k+1)) : Prop where
  len : k < x.d
  first : (e (.inl none)).val = k
  target : x.tag k = 1
  real : ∀ i, x.tag (e (.inl (some i))).val = 0
  label : ∀ i, x.label (e (.inl (some i))).val = (ref i.val).val
  loc : ∀ i, x.loc (ref (i : Chosen X).val).val = (e (.inl (some i))).val
  absent : ∀ i ∉ X, k+1 ≤ x.loc (ref i).val
  head : ∀ j, x.tag (e (.inr (.inl j))).val = 1
  foot : ∀ j, x.tag (e (.inr (.inr j))).val = 2
  follows : ∀ j, (e (.inr (.inl j))).val + 1 = (e (.inr (.inr j))).val
  base : ∀ i u, x.contact (e (.inl (some i))).val (ref u).val = physical A i.val u
  signal : ∀ i, x.column k (ref i).val = f (axis F i)

end

end NR53.Nested
