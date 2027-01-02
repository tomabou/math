import NR53.Rank

/-! P.2. Carrying an identity matrix in the extra columns realizes the
entire invertible matrix of row operations, even for a singular input. -/
set_option autoImplicit false
namespace NR53.Elim
open Finset Matrix
variable {F : Type} [Field F] {X : Grid F} {A : Table F} {n w : ℕ}

def appendId (n w : ℕ) (X : Grid F) : Grid F :=
  rectangle n (w+n) (fun i j =>
    if j < w then X i j else if j = w+i then 1 else 0)

def transform (n w : ℕ) (A : Table F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => A.2 i.val (w+j.val)

theorem append_left (X : Grid F) {i j : ℕ} (hi : i < n) (hj : j < w) :
    appendId n w X i j = X i j := by
  rw [appendId,rectangle_in _ hi (by omega),ite_eq_left hj]

theorem append_right (X : Grid F) (w : ℕ) (i j : Fin n) :
    appendId n w X i.val (w+j.val) = if j = i then 1 else 0 := by
  rw [appendId,rectangle_in _ i.isLt (by omega)]
  simp [Fin.ext_iff]

theorem unit_eval (X : Grid F) (w : ℕ) (i : Fin n) (v : Fin n → F) :
    ∑ k : Fin n, appendId n w X i.val (w+k.val) * v k = v i := by
  simp [append_right,ite_mul]

theorem row_transform (h : Same n (w+n) (appendId n w X) A.2) :
    transform n w A * block n w X = block n w A.2 := by
  ext i j
  let cols : Option (Fin n) → ℕ :=
    fun u => Option.elim u j.val (fun k => w+k.val)
  let c : Option (Fin n) → F := fun u => Option.elim u (-1) (fun k => X k.val j.val)
  have le : ∀ u, cols u < w+n := by
    rintro (_|k)
    · exact j.isLt.trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left k.isLt w
  have u : Relation n (appendId n w X) cols c := by
    intro l hl
    rw [Fintype.sum_option]
    change appendId n w X l j.val * (-1) +
      ∑ k : Fin n, appendId n w X l (w+k.val) * X k.val j.val = 0
    rw [append_left _ hl j.isLt,unit_eval X w (⟨l,hl⟩ : Fin n)
      (fun k => X k.val j.val)]
    simp
  have v := (h cols le c).mp u i.val i.isLt
  rw [Fintype.sum_option] at v
  simp only [cols,c,Option.elim,mul_neg_one,neg_add_eq_zero] at v
  simpa [Matrix.mul_apply,transform,block] using v.symm

theorem invertible_transform (h : Same n (w+n) (appendId n w X) A.2) :
    IsUnit (transform n w A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v u eq
  let cols := fun i : Fin n => w+i.val
  have a : Relation n A.2 cols (v-u) := by
    intro l hl
    have e := congrFun (show (transform n w A) *ᵥ (v-u) = 0 by
      rw [Matrix.mulVec_sub,eq,sub_self]) (⟨l,hl⟩ : Fin n)
    exact e
  have b := (h cols (fun i => Nat.add_lt_add_left i.isLt w) (v-u)).mpr a
  funext i
  have e := (unit_eval X w i (v-u)).symm.trans (b i.val i.isLt)
  exact sub_eq_zero.mp e

theorem extended_same (h : Same n (w+n) (appendId n w X) A.2) : Same n w X A.2 := by
  intro J _ j hj c
  rw [← h j (fun k => (hj k).trans_le (Nat.le_add_right _ _)) c]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [append_left _ hi (hj _)]

def rowOps [DecidableEq F] (n w : ℕ) (X : Grid F) :=
  eliminate n w (w+n) (appendId n w X)

theorem rowOps_spec [DecidableEq F] (n w : ℕ) (X : Grid F) :
    let B := rowOps n w X
    Reduced n w B ∧ IsUnit (transform n w B) ∧
      transform n w B * block n w X = block n w B.2 ∧
      Same n w X B.2 ∧ (block n w X).rank = (live n w B).card := by
  obtain ⟨a,b⟩ := eliminate_spec (Nat.le_add_right w n) n (appendId n w X)
  exact ⟨b,invertible_transform a,row_transform a,extended_same a,
    Same.rank (extended_same a) b le_rfl⟩

end NR53.Elim
