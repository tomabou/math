import PITShift
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# One block array and one small-degree objective

The array interleaves the components inside each variable. The normalized
minor is a proof device. The program evaluates the original weighted sum.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm

variable {s d m n r : ℕ} {F : Type} [Field F]

/-- The second component of the internal index is (factor position, term). -/
def layout (d s n : ℕ) : Row d n × Fin s ≃ Row (d*s) n :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)

def merge (A : Fin s → Block d n F) : Block (d*s) n F :=
  (Matrix.blockDiagonal A).submatrix (layout d s n).symm (layout d s n).symm

def joint (D : Fin s → Data d n F) : Data (d*s) n F :=
  flatMat (merge (fun j => square (D j)))

def extract (M : Block (d*s) n F) (j : Fin s) : Block d n F :=
  M.submatrix (fun i => layout d s n (i,j)) (fun i => layout d s n (i,j))

lemma extract_merge (A : Fin s → Block d n F) (j : Fin s) : extract (merge A) j = A j := by
  ext i k
  simp [extract, merge]

lemma merge_mul (A B : Fin s → Block d n F) :
    merge (fun j => A j * B j) = merge A * merge B := by
  unfold merge
  rw [Matrix.blockDiagonal_mul,Matrix.submatrix_mul_equiv]

lemma merge_drive (u : Point n F) :
    merge (fun _ : Fin s => drive d u) = drive (d*s) u := by
  unfold merge drive
  rw [Matrix.blockDiagonal_diagonal (fun (_ : Fin s) (i : Row d n) => u i.1),
    Matrix.submatrix_diagonal_equiv]
  rfl

lemma merge_gate (D : Fin s → Data d n F) (u : Point n F) :
    merge (fun j => gate (D j) u) = gate (joint D) u := by
  let A := fun _ : Fin s => drive d u
  let B := fun j => square (D j)
  have sub (P Q : Fin s → Block d n F) : merge (P - Q) = merge P - merge Q := by
    unfold merge
    rw [Matrix.blockDiagonal_sub]
    rfl
  have one : merge (1 : Fin s → Block d n F) = 1 := by
    rw [merge,Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]
  change merge (1 - (fun j => A j * B j)) = 1 - drive (d*s) u * merge B
  rw [sub,one,merge_mul,show merge A = drive (d*s) u from merge_drive u]

theorem joint_reg {D : Fin s → Data d n F} {u : Point n F} :
    Reg (joint D) u ↔ ∀ j, Reg (D j) u := by
  unfold Reg
  rw [← merge_gate,merge,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_true_left]

theorem extract_resp {D : Fin s → Data d n F} {u : Point n F}
    (h : Reg (joint D) u) (j : Fin s) :
    extract (resp (joint D) u) j = resp (D j) u := by
  have eq : resp (joint D) u = merge (fun j => resp (D j) u) := by
    apply h.unique
    rw [← merge_gate,← merge_mul]
    have a : (fun j => gate (D j) u * resp (D j) u) = fun _ : Fin s => drive d u :=
      funext fun j => (joint_reg.mp h j).equation
    rw [a,merge_drive]
  rw [eq,extract_merge]

/-- A single shifted determinant divided by its value at the center. -/
def ratio (D : Fin s → Data d n F) (j : Fin s) (v : Point n F)
    (M : Block (d*s) n F) : F :=
  let A := square (D j)
  (1 - drive d v * (A + A * extract M j * A)).det

lemma ratio_resp {D : Fin s → Data d n F} {u : Point n F}
    (h : Reg (joint D) u) (j : Fin s) (v : Point n F) :
    ratio D j v (resp (joint D) u) = (gate (change (D j) u) v).det := by
  unfold ratio
  rw [extract_resp h]
  rfl

/-- Degree accounting by rows, including rows that do not vary at all. -/
theorem fits_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Block d n F → Matrix ι ι F} (e : ι → ℕ)
    (h : ∀ i j, Fits (e i) (fun M => A M i j)) :
    Fits (∑ i, e i) (fun M => (A M).det) := by
  have a (M : Block d n F) : (A M).det = (A M).transpose.det := (Matrix.det_transpose _).symm
  simp only [a,Matrix.det_apply',Matrix.transpose_apply]
  apply Fits.sum
  intro σ _
  exact Fits.scale _ (Fits.prod _ e (fun i _ => h i (σ i)))

lemma fits_cut (A : Block d n F) (j : Fin s) (i k : Row d n) :
    Fits 1 (fun M : Block (d*s) n F => (A * extract M j * A) i k) := by
  simp only [Matrix.mul_apply]
  apply Fits.sum
  intro a _
  apply Fits.rscale
  apply Fits.sum
  intro b _
  exact Fits.scale _ (Fits.entry _ _)

theorem fits_ratio (D : Fin s → Data d n F) (j : Fin s)
    {v : Point n F} {l : ℕ} (sp : Sparse l v) : Fits (d*l) (ratio D j v) := by
  obtain ⟨S,hs,on⟩ := sp
  let e (i : Row d n) : ℕ := if i.1 ∈ S then 1 else 0
  have size : ∑ i, e i ≤ d*l := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    change (∑ _ : Fin d, ∑ i : Fin n, if i ∈ S then 1 else 0) ≤ _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
      smul_eq_mul,mul_one]
    exact Nat.mul_le_mul_left d hs
  let A := square (D j)
  apply Fits.up _ size
  apply fits_det (A := fun M => 1 - drive d v * (A + A * extract M j * A)) e
  intro i k
  simp only [Matrix.sub_apply,drive,Matrix.diagonal_mul,Matrix.add_apply]
  by_cases hi : i.1 ∈ S
  · simp only [e,if_pos hi,sub_eq_add_neg,← neg_mul]
    exact (Fits.scalar _ _).add (Fits.scale _ ((Fits.scalar _ _).add (fits_cut _ _ _ _)))
  · simp only [on i.1 hi,zero_mul,sub_zero]
    exact Fits.scalar _ _

def degree (s d : ℕ) := s * (d * Nat.log 2 s)

def witness (D : Fin s → Data d n F) (b : Fin r → Fin s)
    (v : Fin r → Point n F) (M : Block (d*s) n F) : F :=
  (Matrix.of fun i k => ratio D (b k) (v i) M).det

lemma fits_witness (D : Fin s → Data d n F) (b : Fin r → Fin s)
    {v : Fin r → Point n F} (sp : ∀ i, Sparse (Nat.log 2 s) (v i)) (le : r ≤ s) :
    Fits (degree s d) (witness D b v) := by
  have h := fits_det (A := fun M => Matrix.of (fun i k => ratio D (b k) (v i) M))
    (fun _ => d * Nat.log 2 s) (fun i k => fits_ratio D _ (sp i))
  apply h.up
  simpa [degree] using Nat.mul_le_mul_right (d * Nat.log 2 s) le

def cores (d : ℕ) (p : Batch s m n F) (a : Point n F) (j : Fin s) : Data d n F :=
  (project (stack d (p j).2.2) (atVal (p j).2 a)).2

def GoodBase (p : Batch s m n F) (a : Point n F) : Prop :=
  ∀ j, (∃ x, vals p x j ≠ 0) → vals p a j ≠ 0

theorem pivot_formula {p : Input m m n F} {a : Point n F} (valid : Valid d p)
    (ha : (atVal p a).det ≠ 0) (u : Point n F) :
    (atVal p (a+u)).det = (atVal p a).det *
      (gate (project (stack d p.2) (atVal p a)).2 u).det := by
  let U := (stack d p.2).1
  let V := (stack d p.2).2
  have add : atVal p (a+u) = atVal p a + U * (drive d u * V) := by
    rw [eval_add,← Matrix.mul_assoc,show U * drive d u * V = _ from stack_mul valid u]
    rfl
  rw [add,Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr ha)]
  simp only [gate,project,pivot,LA.solve_inv 0 ha,square_flatMat,Matrix.mul_neg,sub_neg_eq_add,
    Matrix.mul_assoc,U,V]

variable {p : Batch s m n F} {a u : Point n F}

theorem live_at (valid : Admissible d p) (good : GoodBase p a)
    (hu : Reg (joint (cores d p a)) u) (j : Fin s)
    (live : ∃ x, vals p x j ≠ 0) : vals p (a+u) j ≠ 0 := by
  have h := good j live
  unfold vals
  rw [pivot_formula (valid j) h u]
  exact mul_ne_zero h (joint_reg.mp hu j)

theorem ratio_formula (valid : Admissible d p) (good : GoodBase p a)
    (hu : Reg (joint (cores d p a)) u) (v : Point n F) (j : Fin s) :
    vals p (a+u+v) j = vals p (a+u) j *
      ratio (cores d p a) j v (resp (joint (cores d p a)) u) := by
  by_cases hj : ∃ x, vals p x j ≠ 0
  · have det (w : Point n F) : vals p (a+w) j =
        vals p a j * (gate (cores d p a j) w).det :=
      pivot_formula (valid j) (good j hj) w
    rw [ratio_resp hu,add_assoc,det,det,(joint_reg.mp hu j).factor,Matrix.det_mul]
    ac_rfl
  · have zero (x : Point n F) : vals p x j = 0 := by
      by_contra h
      exact hj ⟨x,h⟩
    rw [zero,zero,zero_mul]

theorem minor_formula (valid : Admissible d p) (good : GoodBase p a)
    (hu : Reg (joint (cores d p a)) u) (b : Fin r → Fin s) (v : Fin r → Point n F) :
    (minor (vals p) b v (a+u)).det =
      (∏ i, vals p (a+u) (b i)) *
      witness (cores d p a) b v (resp (joint (cores d p a)) u) := by
  let M := resp (joint (cores d p a)) u
  let A : Mat r r F := Matrix.of fun i k => ratio (cores d p a) (b k) (v i) M
  have h : minor (vals p) b v (a+u) =
      Matrix.of fun i j => vals p (a+u) (b j) * A i j := by
    ext i j
    exact ratio_formula valid good hu (v i) (b j)
  rw [h]
  exact Matrix.det_mul_row _ A

/-- A successful trial exists for the full minor. No algorithm has to
calculate the basis, the dimension, or the normalized objective. -/
theorem hit_minor [Infinite F] {z : Point n F} {L : ℕ} {grid : Finset F}
    (valid : Admissible d p) (good : GoodBase p a)
    (hh : Hitter (joint (cores d p a)) (degree s d) L grid z)
    (b : Fin r → Fin s) {v : Fin r → Point n F}
    (sp : ∀ i, Sparse (Nat.log 2 s) (v i)) (le : r ≤ s)
    (live : ∃ x, (minor (vals p) b v x).det ≠ 0) :
    ∃ y, Small L grid y ∧ (minor (vals p) b v (a+(z+y))).det ≠ 0 := by
  let D := joint (cores d p a)
  have deg := minor_deg (f := vals p) (m := m) (fun j => det_line (p j).2) b v
  have t : Along (r*m) (fun u => (minor (vals p) b v (a+u)).det ≠ 0) := by
    simpa only [add_comm _ a] using (translate_deg deg a).nonzero
  obtain ⟨x,hx⟩ := live
  obtain ⟨u,hu,h⟩ := meet (along_reg D) t ⟨0,by simp⟩
    ⟨x-a,by rwa [add_sub_cancel]⟩
  rw [minor_formula valid good hu] at h
  have w := (mul_ne_zero_iff.mp h).2
  obtain ⟨y,sm,reg,ne⟩ := (hh _ (fits_witness _ b sp le)).mp ⟨u,hu,w⟩
  refine ⟨y,sm,?_⟩
  rw [minor_formula valid good reg]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) ne
  intro i _
  apply live_at valid good reg (b i)
  by_contra! all
  exact hx (Matrix.det_eq_zero_of_column_eq_zero i (fun j => all (x+v j)))

end BoundedRank.PIT
