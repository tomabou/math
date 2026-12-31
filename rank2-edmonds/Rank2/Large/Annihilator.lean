import Rank2.Large.Separate

/-! Local constraints are the kernel of the transpose, over the
ground field with its bilinear pairing. All cardinalities below also
hold at rank zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module Finset
variable {T I J U K : Type} [Field K] [Fintype T] [Fintype I] [Fintype J]
  {A : Matrix T I K} {B : Matrix T J K} {P : Matrix T T K} {D : Finset T}

def ann (A : Matrix T I K) := LinearMap.ker Aᵀ.mulVecLin

omit [Fintype I] in
theorem ann_row (A : Matrix T I K) (x : T → K) :
    x ∈ ann A ↔ replicateRow Unit x * A = 0 := by
  rw [ann,LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose]
  constructor
  · intro h; ext _ i; exact congrFun h i
  · intro h; ext i; exact congrFun (congrFun h ()) i

theorem ann_dim (A : Matrix T I K) :
    A.rank + finrank K (ann A) = Fintype.card T := by
  rw [← Matrix.rank_transpose,ann,Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker,finrank_pi]

omit [Fintype I] [Fintype J] in
theorem ann_cols (A : Matrix T I K) (B : Matrix T J K) :
    ann (fromCols A B) = ann A ⊓ ann B := by
  ext x
  simp only [ann,LinearMap.mem_ker,Submodule.mem_inf,mulVecLin_apply]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i),funext fun j => congrFun h (Sum.inr j)⟩
  · rintro ⟨h₁,h₂⟩
    ext (i|j)
    · exact congrFun h₁ i
    · exact congrFun h₂ j

omit [Fintype T] in
theorem ranges_cols (A : Matrix T I K) (B : Matrix T J K) :
    (fromCols A B).mulVecLin.range = A.mulVecLin.range ⊔ B.mulVecLin.range := by
  refine le_antisymm (range_le ?_) (sup_le (range_le ?_) (range_le ?_))
  · rintro (i|j)
    · exact mem_sup_left (cols_range i)
    · exact mem_sup_right (cols_range j)
  · exact fun i => cols_range (Sum.inl i)
  · exact fun j => cols_range (Sum.inr j)

omit [Fintype T] in
theorem range_factor (h : A.mulVecLin.range ≤ B.mulVecLin.range) :
    ∃ D : Matrix J I K, A = B*D := by
  choose f hf using fun i => h (cols_range i)
  refine ⟨Matrix.of (fun j i => f i j),?_⟩
  ext j i
  exact (congrFun (hf i) j).symm

theorem ann_le : ann A ≤ ann B ↔ B.mulVecLin.range ≤ A.mulVecLin.range := by
  constructor
  · intro h
    have he : ann (fromCols A B) = ann A := (ann_cols _ _).trans (inf_eq_left.mpr h)
    have h₁ := ann_dim (fromCols A B)
    rw [he] at h₁
    have h₂ := ann_dim A
    have hr : (fromCols A B).rank = A.rank := by omega
    rw [Matrix.rank,ranges_cols] at hr
    have hx := eq_of_le_of_finrank_eq le_sup_left hr.symm
    exact le_sup_right.trans hx.ge
  · intro h
    obtain ⟨Q,rfl⟩ := range_factor h
    intro x hx
    rw [ann_row,← Matrix.mul_assoc,(ann_row _ _).mp hx,Matrix.zero_mul]

theorem ann_eq : ann A = ann B ↔ A.mulVecLin.range = B.mulVecLin.range := by
  rw [le_antisymm_iff,ann_le,ann_le,le_antisymm_iff,and_comm]

theorem Chart.generates (h : Chart P D (ann A)) :
    Pᵀ.mulVecLin.range = A.mulVecLin.range := by
  rw [← ann_eq]
  unfold ann
  rw [Matrix.transpose_transpose]
  exact h.kernel

omit [Fintype I] in
theorem rows_ann (A : Matrix T I K) (B : Matrix U T K) [Fintype U] :
    Rows B (ann A) ↔ B*A = 0 := by
  constructor
  · intro h
    ext i j
    exact congrFun (congrFun ((ann_row _ _).mp (h.entry i)) ()) j
  · intro h
    apply Rows.of_entry
    intro i
    rw [ann_row]
    ext _ j
    exact congrFun (congrFun h i) j

theorem annihilated (h : ann A ≤ ann B) {L : Matrix U T K} (ha : L*A = 0) : L*B = 0 := by
  obtain ⟨Q,rfl⟩ := range_factor (ann_le.mp h)
  rw [← Matrix.mul_assoc,ha,Matrix.zero_mul]

variable {m b : ℕ} {g : Gauge K}

omit [Fintype I] [Fintype J] in
theorem ann_short {L : Matrix I (Line m) K} {C Y : Matrix (Line m) (Line m) K}
    {R : Matrix (Line m) J K} (ha : Reach.Structure) (hl : Reach.Live L)
    (ht : Reach.TestMatrix C R Y) (hz : L*Y = 0) (hs : Small g b L) (hb : 2 ≤ b) :
    Generated g b (ann Y) := by
  let S := Reach.ShortRows L Y
  have he : span K S = ann Y := by
    apply le_antisymm
    · exact span_le.mpr fun v hv => (ann_row _ _).mpr hv.1
    · exact fun v hv => ha.rows hl ht hz v ((ann_row _ _).mp hv)
  refine ⟨S,he,?_⟩
  intro v hv i
  rcases hv.2 with ⟨j,rfl⟩|⟨s,j,rfl⟩
  · by_cases h : i = j
    · subst i; simpa using (height_one g).trans hb
    · simpa [Pi.single_eq_of_ne h] using (height_zero g).trans hb
  · change height g ((L * Reach.mask s K) j i) ≤ b
    rw [Reach.mask,Matrix.mul_diagonal]
    split
    · rw [mul_one]; exact hs _ _
    · rw [mul_zero]; exact (height_zero g).trans hb

end Rank2.Large
