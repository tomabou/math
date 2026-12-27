import BDCoeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Restriction to a subset of the labels

Zero extension of the variables pads both row and column indices
of the response. Sylvester's identity also preserves regularity.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open Matrix

variable {d h k n : ℕ} {F : Type} [Field F]

def extendPt (f : Inc k n) (x : Point k F) : Point n F :=
  Function.extend f x 0

@[simp] lemma extendPt_at (f : Inc k n) (x : Point k F) (i : Fin k) :
    extendPt f x (f i) = x i := f.injective.extend_apply _ _ _

lemma extendPt_out (f : Inc k n) (x : Point k F) (j : Fin n) (out : j ∉ Set.range f) :
    extendPt f x j = 0 := Function.extend_apply' _ _ _ out

def embedRow (f : Inc k n) (p : Row d k) : Row d n := (f p.1,p.2)

lemma embedRow_inj (f : Inc k n) : Function.Injective (embedRow (d := d) f) := by
  rintro ⟨a,b⟩ ⟨c,e⟩ h
  simpa [embedRow, f.injective.eq_iff] using h

def projRows (f : Inc k n) : Matrix (Row d k) (Row d n) F :=
  (1 : Block d n F).submatrix (embedRow f) (Equiv.refl _)

def insRows (f : Inc k n) : Matrix (Row d n) (Row d k) F :=
  (1 : Block d n F).submatrix (Equiv.refl _) (embedRow f)

def embedMat (f : Inc k n) (M : Block d k F) : Block d n F :=
  insRows f * M * projRows f

lemma compress_eq (f : Inc k n) (D : Data d n F) :
    projRows f * square D * insRows f = square (pull D f) := by
  rw [projRows, insRows, Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  rfl

lemma embedMat_at (f : Inc k n) (M : Block d k F) (i j : Row d k) :
    embedMat f M (embedRow f i) (embedRow f j) = M i j := by
  simp [embedMat,insRows,projRows, Matrix.mul_apply, Matrix.one_apply,
    (embedRow_inj f).eq_iff]

lemma embedMat_left (f : Inc k n) (M : Block d k F) (i j : Row d n)
    (miss : i ∉ Set.range (embedRow f)) : embedMat f M i j = 0 := by
  have left : ∀ a, i ≠ embedRow f a := fun a e => miss ⟨a,e.symm⟩
  simp [embedMat, insRows, Matrix.mul_apply, left]

lemma embedMat_right (f : Inc k n) (M : Block d k F) (i j : Row d n)
    (miss : j ∉ Set.range (embedRow f)) : embedMat f M i j = 0 := by
  have right : ∀ b, embedRow f b ≠ j := fun b e => miss ⟨b,e⟩
  simp [embedMat, projRows, Matrix.mul_apply, right]

lemma extend_drive (f : Inc k n) (x : Point k F) :
    drive d (extendPt f x) = embedMat f (drive d x) := by
  ext i j
  by_cases mi : i ∈ Set.range (embedRow f)
  · obtain ⟨a,rfl⟩ := mi
    by_cases mj : j ∈ Set.range (embedRow f)
    · obtain ⟨b,rfl⟩ := mj
      rw [embedMat_at,drive,drive,diagonal_apply,diagonal_apply]
      simp only [(embedRow_inj f).eq_iff]
      simp [embedRow]
    rw [embedMat_right _ _ _ _ mj, drive, diagonal_apply_ne]
    intro e
    exact mj ⟨a,e⟩
  rw [embedMat_left _ _ _ _ mi, drive, diagonal_apply]
  have out : i.1 ∉ Set.range f := by
    rintro ⟨a,ha⟩
    exact mi ⟨(a,i.2), Prod.ext ha rfl⟩
  simp [extendPt_out f x _ out]

lemma extend_gate (f : Inc k n) (D : Data d n F) (x : Point k F) :
    gate D (extendPt f x) = (1 : Block d n F) -
      insRows (d := d) (F := F) f * (drive d x * (projRows (d := d) (F := F) f * square D)) := by
  rw [gate, extend_drive, embedMat]
  simp only [Matrix.mul_assoc]

lemma extend_reg (f : Inc k n) (D : Data d n F) (x : Point k F) :
    Reg D (extendPt f x) ↔ Reg (pull D f) x := by
  unfold Reg
  rw [extend_gate, det_one_sub_mul_comm, Matrix.mul_assoc (drive d x), compress_eq]
  rfl

lemma extend_resp (f : Inc k n) (D : Data d n F) {x : Point k F}
    (ok : Reg (pull D f) x) :
    resp D (extendPt f x) = embedMat f (resp (pull D f) x) := by
  apply ((extend_reg _ _ _).mpr ok).unique
  have H : gate D (extendPt f x) * insRows f = insRows f * gate (pull D f) x := by
    rw [extend_gate, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (insRows f),
      Matrix.mul_assoc (drive d x), compress_eq, gate, Matrix.mul_sub, Matrix.mul_one]
  rw [embedMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, H, Matrix.mul_assoc (insRows f),
    ok.equation, extend_drive]
  rfl

lemma slot_range (f : Inc k n) (M : Block d k F) (a : OI.Slot d n)
    (hn : slot 1 (embedMat f M) a ≠ 0) : ∃ b, OI.move f b = a := by
  rcases a with _|⟨i,j⟩
  · exact ⟨none,rfl⟩
  have left : i ∈ Set.range (embedRow f) := by
    by_contra h
    exact hn (embedMat_left _ _ _ _ h)
  have right : j ∈ Set.range (embedRow f) := by
    by_contra h
    exact hn (embedMat_right _ _ _ _ h)
  obtain ⟨u,rfl⟩ := left
  obtain ⟨v,rfl⟩ := right
  exact ⟨some (u,v),rfl⟩

theorem tensor_embed (f : Inc k n) (M : Block d k F) :
    tensor h (embedMat f M) = padding f (tensor h M) := by
  have eq : ∀ a : OI.Slot d k, slot 1 (embedMat f M) (OI.move f a) = slot 1 M a := by
    rintro (_|⟨i,j⟩)
    · rfl
    · exact embedMat_at _ _ _ _
  have P := padding_spec f (tensor h M)
  funext q
  by_cases mem : q ∈ Set.range (OI.reword f)
  · obtain ⟨p,rfl⟩ := mem
    rw [P.1]
    simp only [tensor,OI.reword,eq]
  rw [P.2 _ mem]
  by_contra H
  have existsb : ∀ i, ∃ b, OI.move f b = q i := by
    intro i
    apply slot_range f M
    intro bad
    exact H (Finset.prod_eq_zero (Finset.mem_univ i) bad)
  choose b hb using existsb
  exact mem ⟨b,funext hb⟩

theorem proper_substitution [Infinite F] {D : Data d n F} (done : Done (observations d) h D)
    (L : Covec d h n F) {x : Point n F} (ok : Reg D x)
    (hit : L (tensor h (resp D x)) ≠ 0) :
    ∃ y : Point n F, (∃ i, y i = 0) ∧ Reg D y ∧ L (tensor h (resp D y)) ≠ 0 := by
  obtain ⟨k,lt,f,y,hy,ne⟩ := proper_hit done L ok hit
  refine ⟨extendPt f y,?_, (extend_reg _ _ _).mpr hy,?_⟩
  · by_contra! bad
    have surj : Function.Surjective f := by
      intro i
      by_contra miss
      exact bad i (extendPt_out f y _ miss)
    have le := Fintype.card_le_of_surjective _ surj
    simp only [Fintype.card_fin] at le
    exact lt.not_ge le
  · rwa [extend_resp f D hy, tensor_embed]

end BoundedRank
