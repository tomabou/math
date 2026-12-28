import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import WeightedEdmonds.Compression.Lattices

/-
Integer projection data on an arbitrary subset of rows.
Inactive positions in a Gram matrix are padded by identity, so all
matrices have the same shape throughout the reduction.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling

abbrev J (n : ℕ) := Fin (n+1)
abbrev V (n : ℕ) := Weight (n+1)
abbrev Rows (n : ℕ) := Matrix (J n) (J n) ℤ
abbrev Mask (n : ℕ) := Finset (J n)

variable {n : ℕ} {S T : Mask n} {A : Rows n} {x y b : V n} {i : J n}

def gram (A : Rows n) (S : Mask n) : Rows n :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then A i ⬝ᵥ A j else if i = j then 1 else 0

def volume (A : Rows n) (S : Mask n) := (gram A S).det

def rhs (A : Rows n) (S : Mask n) (x : V n) : V n :=
  fun j => if j ∈ S then A j ⬝ᵥ x else 0

def co (A : Rows n) (S : Mask n) (x : V n) : V n :=
  (gram A S).cramer (rhs A S x)

def ray (A : Rows n) (S : Mask n) (x : V n) : V n :=
  volume A S • x - co A S x ᵥ* A

def On (S : Mask n) (b : V n) : Prop := ∀ i, i ∉ S → b i = 0

def Orth (A : Rows n) (S : Mask n) (y : V n) : Prop := ∀ i ∈ S, A i ⬝ᵥ y = 0

theorem norm_nonnegative (x : V n) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem norm_positive (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (norm_nonnegative x) fun h => hx (dotProduct_self_eq_zero.mp h.symm)

theorem inactive (A : Rows n) (h : i ∉ S) (b : V n) : ((gram A S) *ᵥ b) i = b i := by
  simp [mulVec,dotProduct,gram,h]

theorem co_equation (A : Rows n) (S : Mask n) (x : V n) :
    (gram A S) *ᵥ co A S x = volume A S • rhs A S x :=
  Matrix.mulVec_cramer ..

theorem co_on (A : Rows n) (S : Mask n) (x : V n) : On S (co A S x) := by
  intro j hj
  rw [← inactive A hj (co A S x),co_equation]
  simp [rhs,hj]

theorem linear_dot (A : Rows n) (b y : V n) :
    b ᵥ* A ⬝ᵥ y = ∑ j, b j * (A j ⬝ᵥ y) := by
  rw [← dotProduct_mulVec]
  rfl

theorem linear_orth (hb : On S b) (hy : Orth A S y) : b ᵥ* A ⬝ᵥ y = 0 := by
  rw [linear_dot]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j ∈ S
  · rw [hy j h,mul_zero]
  · rw [hb j h,zero_mul]

theorem active (A : Rows n) (hi : i ∈ S) (hb : On S b) :
    ((gram A S) *ᵥ b) i = b ᵥ* A ⬝ᵥ A i := by
  rw [linear_dot]
  change (∑ j, gram A S i j * b j) = _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · simp [gram,hi,hj,dotProduct_comm (A i),mul_comm]
  · simp [hb j hj]

theorem ray_orth (A : Rows n) (S : Mask n) (x : V n) : Orth A S (ray A S x) := by
  intro i hi
  rw [dotProduct_comm,ray,sub_dotProduct,smul_dotProduct,
    ← active A hi (co_on A S x),co_equation]
  simp [rhs,hi,dotProduct_comm x]

theorem ray_dot (x : V n) (hy : Orth A S y) :
    ray A S x ⬝ᵥ y = volume A S * (x ⬝ᵥ y) := by
  rw [ray,sub_dotProduct,smul_dotProduct,linear_orth (co_on A S x) hy,sub_zero,smul_eq_mul]

theorem ray_norm (A : Rows n) (S : Mask n) (x : V n) :
    ray A S x ⬝ᵥ ray A S x = volume A S * (ray A S x ⬝ᵥ x) := by
  rw [ray_dot _ (ray_orth A S _),dotProduct_comm x]

theorem ray_symm (hv : volume A S ≠ 0) (x y : V n) :
    ray A S x ⬝ᵥ y = ray A S y ⬝ᵥ x := by
  apply mul_left_cancel₀ hv
  rw [dotProduct_comm _ y,dotProduct_comm _ x,← ray_dot _ (ray_orth A S _),
    ← ray_dot _ (ray_orth A S _),dotProduct_comm]

theorem ray_upper (hv : 0 < volume A S) (x : V n) :
    ray A S x ⬝ᵥ x ≤ volume A S * (x ⬝ᵥ x) := by
  have h0 := norm_nonnegative (co A S x ᵥ* A)
  have h1 := linear_orth (co_on A S x) (ray_orth A S x)
  rw [ray,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h1
  have h2 : 0 ≤ co A S x ᵥ* A ⬝ᵥ x :=
    nonneg_of_mul_nonneg_right (show 0 ≤ volume A S * (co A S x ᵥ* A ⬝ᵥ x) by omega) hv
  rw [ray,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  exact sub_le_self _ h2

end RCost.Lattice

end

/-
Integer bordered-Gram formula, proved by one cofactor identity.
No division or real inner-product space is needed for positivity.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling

variable {n : ℕ} {S : Mask n} {A : Rows n} {i : J n} {w : V n}

theorem gram_empty (A : Rows n) : gram A ∅ = 1 := by
  ext
  simp [gram,Matrix.one_apply]

theorem volume_empty (A : Rows n) : volume A ∅ = 1 := by
  simp [volume,gram_empty]

theorem ray_empty (A : Rows n) (x : V n) : ray A ∅ x = x := by
  have h : co A ∅ x = 0 := funext fun _ => co_on A ∅ x _ (Finset.notMem_empty _)
  rw [ray,volume_empty,h,one_smul,zero_vecMul,sub_zero]

theorem inactive_adjugate (A : Rows n) (hi : i ∉ S) :
    (gram A S).adjugate i i = volume A S := by
  rw [volume,det_eq_sum_mul_adjugate_row _ i]
  simp [gram,hi]

theorem border_adjugate (A : Rows n) (hi : i ∉ S) :
    (gram A (insert i S)).adjugate i i = volume A S := by
  rw [← inactive_adjugate A hi,adjugate_fin_succ_eq_det_submatrix,
    adjugate_fin_succ_eq_det_submatrix]
  congr 2
  ext j l
  simp [gram,Fin.succAbove_ne]

def delta (A : Rows n) (S : Mask n) (i : J n) : V n :=
  Pi.single i (volume A S) - co A S (A i)

theorem delta_on (A : Rows n) (S : Mask n) (i : J n) :
    On (insert i S) (delta A S i) := by
  intro j hj
  have hh := not_or.mp (mt Finset.mem_insert.mpr hj)
  simp [delta,Pi.single_eq_of_ne hh.1,co_on A S (A i) j hh.2]

theorem delta_at (A : Rows n) (hi : i ∉ S) : delta A S i i = volume A S := by
  simp [delta,co_on A S (A i) i hi]

theorem delta_vec (A : Rows n) (S : Mask n) (i : J n) :
    delta A S i ᵥ* A = ray A S (A i) := by
  rw [delta,sub_vecMul,single_vecMul]
  rfl

theorem delta_mul (A : Rows n) (S : Mask n) (i : J n) :
    gram A (insert i S) *ᵥ delta A S i =
      Pi.single i (ray A S (A i) ⬝ᵥ A i) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [active A (Finset.mem_insert_self ..) (delta_on A S i),delta_vec,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hj]
  by_cases hs : j ∈ S
  · rw [active A (Finset.mem_insert_of_mem hs) (delta_on A S i),delta_vec,dotProduct_comm,
      ray_orth A S (A i) _ hs]
  have hu : j ∉ insert i S := by simp [hj,hs]
  rw [inactive A hu,delta_on A S i _ hu]

theorem adj_mul_vec (A : Rows n) (v : V n) :
    A.adjugate *ᵥ A *ᵥ v = A.det • v := by
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

theorem volume_insert (hi : i ∉ S) (h : volume A S ≠ 0) :
    volume A (insert i S) = ray A S (A i) ⬝ᵥ A i := by
  have he := congrFun (adj_mul_vec (gram A (insert i S)) (delta A S i)) i
  rw [delta_mul,Pi.smul_apply,smul_eq_mul,delta_at A hi] at he
  change _ ⬝ᵥ Pi.single i _ = _ at he
  rw [dotProduct_single,border_adjugate A hi,mul_comm (volume A S)] at he
  exact mul_right_cancel₀ h he.symm

theorem vec_nonzero (ha : A.det ≠ 0) (hw : w ≠ 0) : w ᵥ* A ≠ 0 := by
  intro he
  have hu := congrArg (fun v => v ᵥ* A.adjugate) he
  simp only [vecMul_vecMul,mul_adjugate,vecMul_smul,vecMul_one,zero_vecMul] at hu
  exact (smul_ne_zero ha hw) hu

theorem volume_pos (ha : A.det ≠ 0) (S : Mask n) : 0 < volume A S := by
  induction S using Finset.induction_on with
  | empty => rw [volume_empty]; decide
  | @insert i S hi ih =>
    have hδ : delta A S i ≠ 0 := fun h =>
      ih.ne' ((delta_at A hi).symm.trans (congrFun h i))
    have hv := vec_nonzero ha hδ
    rw [delta_vec] at hv
    have hh := norm_positive hv
    rw [ray_norm,← volume_insert hi ih.ne'] at hh
    exact pos_of_mul_pos_right hh ih.le

end RCost.Lattice

end

/-
The last coefficient in a simultaneous projection is the adjacent
Gram numerator. A two-row determinant identity gives the exact swap
criterion in integer arithmetic.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling

variable {n : ℕ} {S T : Mask n} {A : Rows n} {i j : J n} {b x y : V n}

theorem linear_extra (hb : On (insert i S) b) (hy : Orth A S y) :
    b ᵥ* A ⬝ᵥ y = b i * (A i ⬝ᵥ y) := by
  rw [linear_dot,Finset.sum_eq_single i]
  · intro j _ hj
    by_cases hm : j ∈ S
    · rw [hy j hm,mul_zero]
    · rw [hb j (by simp [hj,hm]),zero_mul]
  · simp

theorem extra_identity (i : J n) (x : V n) (hy : Orth A S y) :
    volume A (insert i S) * (x ⬝ᵥ y) = ray A (insert i S) x ⬝ᵥ y +
      co A (insert i S) x i * (A i ⬝ᵥ y) := by
  rw [ray,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    linear_extra (co_on A (insert i S) x) hy,sub_add_cancel]

theorem Orth.mono (h : Orth A T x) (hs : S ⊆ T) : Orth A S x := fun _ hj => h _ (hs hj)

theorem last_co (ha : A.det ≠ 0) (hi : i ∉ S) (x : V n) :
    co A (insert i S) x i = ray A S (A i) ⬝ᵥ x := by
  have h := extra_identity i x (ray_orth A S (A i))
  have ht := ray_orth A (insert i S) x
  have hu : ray A (insert i S) x ⬝ᵥ ray A S (A i) = 0 := by
    rw [dotProduct_comm,ray_dot _ (Orth.mono ht (Finset.subset_insert ..)),
      ht i (Finset.mem_insert_self ..),mul_zero]
  rw [hu,zero_add,dotProduct_comm x,dotProduct_comm (A i),
    ← volume_insert hi (volume_pos ha S).ne',mul_comm (volume A (insert i S))] at h
  exact mul_right_cancel₀ (volume_pos ha _).ne' h.symm

theorem adjacent_identity (ha : A.det ≠ 0) (hi : i ∉ S) (hj : j ∉ S) (hne : j ≠ i) :
    volume A (insert i S) * volume A (insert j S) =
      volume A S * volume A (insert j (insert i S)) + (co A (insert i S) (A j) i)^2 := by
  have h := extra_identity i (A j) (ray_orth A S (A j))
  have hu : ray A (insert i S) (A j) ⬝ᵥ ray A S (A j) =
      volume A S * volume A (insert j (insert i S)) := by
    have ht := Orth.mono (ray_orth A (insert i S) (A j)) (Finset.subset_insert i S)
    rw [dotProduct_comm,ray_dot _ ht,dotProduct_comm (A j),
      ← volume_insert (by simp [hj,hne] : j ∉ insert i S) (volume_pos ha _).ne']
  rw [hu,dotProduct_comm (A j),← volume_insert hj (volume_pos ha S).ne',
    dotProduct_comm (A i),ray_symm (volume_pos ha S).ne' (A j) (A i),
    ← last_co ha hi (A j),← pow_two] at h
  exact h

end RCost.Lattice

end

/-
A simultaneous integral row reduction is one unimodular shear.  All
prefix Gram volumes stay unchanged under a reduction by earlier rows.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling

variable {n : ℕ} {S T : Mask n} {A B R : Rows n} {i j : J n} {q : V n}

def shear (i : J n) (q : V n) : Rows n :=
  (1 : Rows n).updateRow i (Pi.single i 1 - q)

def slide (A : Rows n) (i : J n) (q : V n) := shear i q * A

theorem shear_det (hq : q i = 0) : (shear i q).det = 1 := by
  have h := det_updateRow_sum (1 : Rows n) i (Pi.single i 1 - q)
  rw [← vecMul_eq_sum,vecMul_one] at h
  simpa [shear,hq] using h

theorem slide_det (A : Rows n) (hq : q i = 0) : (slide A i q).det = A.det := by
  rw [slide,det_mul,shear_det hq,one_mul]

theorem shear_at (i : J n) (q : V n) : shear i q i = Pi.single i 1 - q :=
  updateRow_self

theorem shear_away (hji : j ≠ i) (q : V n) : shear i q j = Pi.single j 1 := by
  rw [shear,updateRow_ne hji]
  ext l
  simp [one_apply,Pi.single_apply,eq_comm]

theorem slide_at (A : Rows n) (i : J n) (q : V n) :
    slide A i q i = A i - q ᵥ* A := by
  rw [slide,mul_apply_eq_vecMul,shear_at,sub_vecMul,single_vecMul,one_smul]
  rfl

theorem slide_away (A : Rows n) (hji : j ≠ i) (q : V n) : slide A i q j = A j := by
  rw [slide,mul_apply_eq_vecMul,shear_away hji,single_vecMul,one_smul]
  rfl

theorem gram_congr (h : ∀ j ∈ S, A j = B j) : gram A S = gram B S := by
  ext i j
  by_cases a : i ∈ S
  · by_cases b : j ∈ S
    · simp [gram,a,b,h i a,h j b]
    · simp [gram,b]
  · simp [gram,a]

theorem gram_mul (A : Rows n) (hl : ∀ i ∈ S, On S (R i))
    (hr : ∀ i ∉ S, R i = Pi.single i 1) :
    gram (R * A) S = R * gram A S * Rᵀ := by
  ext i j
  change gram (R*A) S i j = (R i ᵥ* gram A S) ⬝ᵥ R j
  rw [← dotProduct_mulVec]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [show gram (R*A) S i j = (R*A) i ⬝ᵥ (R*A) j by simp [gram,hi,hj],
        mul_apply_eq_vecMul,mul_apply_eq_vecMul]
      rw [linear_dot]
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : l ∈ S
      · rw [active A h (hl j hj),dotProduct_comm (A l)]
      · rw [hl i hi l h,zero_mul,zero_mul]
    · rw [dotProduct_mulVec,hr j hj,dotProduct_single,mul_one]
      have h : i ≠ j := fun e => hj (e ▸ hi)
      have hz : (R i ᵥ* gram A S) j = 0 := by
        change (∑ l, R i l * gram A S l j) = _
        simp [gram,hj,hl i hi j hj]
      rw [hz]
      simp [gram,h,hj]
  · rw [hr i hi,single_dotProduct,inactive A hi,one_mul]
    by_cases hj : j ∈ S
    · have h : i ≠ j := fun e => hi (e.symm ▸ hj)
      simp [gram,hi,h,hl j hj i hi]
    · simp [gram,hi,hj,hr j hj,Pi.single_apply]

theorem volume_slide (A : Rows n) (hq : q i = 0) (hs : i ∈ S → On S q) :
    volume (slide A i q) S = volume A S := by
  unfold volume
  by_cases hi : i ∈ S
  · have hl : ∀ j ∈ S, On S (shear i q j) := by
      intro j hj l h
      have hn : l ≠ j := fun e => h (e.symm ▸ hj)
      by_cases e : j = i
      · subst j
        simp [shear_at,Pi.single_eq_of_ne hn,hs hi l h]
      · simp [shear_away e,Pi.single_eq_of_ne hn]
    have hr : ∀ j ∉ S, shear i q j = Pi.single j 1 :=
      fun j hj => shear_away (fun e : j = i => hj (e.symm ▸ hi)) q
    rw [slide,gram_mul A hl hr,det_mul,det_mul,det_transpose,shear_det hq,mul_one,one_mul]
  · rw [gram_congr (A := slide A i q) (B := A)
      (fun j hj => slide_away A (fun e : j = i => hi (e ▸ hj)) q)]

end RCost.Lattice

end

/-
Exact integer rounding for one row. All coordinates use the same
positive Gram denominator. The nearest-integer inequality for the
last coordinate suffices for the adjacent test.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress

variable {n : ℕ} {S T : Mask n} {A B : Rows n} {i j : J n} {q : V n}

theorem ray_congr (h : ∀ j ∈ S, A j = B j) (x : V n) : ray A S x = ray B S x := by
  have hr : rhs A S x = rhs B S x := by
    ext j
    by_cases hj : j ∈ S
    · simp [rhs,hj,h j hj]
    · simp [rhs,hj]
  have hv : volume A S = volume B S := congrArg Matrix.det (gram_congr h)
  have hc : co A S x = co B S x := by rw [co,co,gram_congr h,hr]
  rw [ray,ray,hv,hc,vecMul_eq_sum,vecMul_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · rw [h j hj]
  · rw [co_on B S x j hj,zero_smul,zero_smul]

theorem co_slide (ha : A.det ≠ 0) (hi : i ∉ S) (hj : j ∉ S) (hne : j ≠ i)
    (hq : On (insert i S) q) :
    co (slide A j q) (insert i S) (slide A j q j) i =
      co A (insert i S) (A j) i - volume A (insert i S) * q i := by
  have hz := hq j (by simp [hne,hj])
  have he : ∀ l ∈ S, slide A j q l = A l :=
    fun l hl => slide_away A (fun e : l = j => hj (e ▸ hl)) _
  rw [last_co (by rw [slide_det _ hz]; exact ha) hi,
    last_co ha hi,slide_away A hne.symm,slide_at,ray_congr he,dotProduct_sub,
    dotProduct_comm _ (q ᵥ* A),linear_extra hq (ray_orth A S (A i)),
    dotProduct_comm (A i),← volume_insert hi (volume_pos ha S).ne',mul_comm (q i)]

def coeffs (A : Rows n) (T : Mask n) (x : V n) : V n :=
  fun j => nearest (co A T x j) (volume A T).toNat

theorem zero_nearest (D : ℕ) : nearest 0 D = 0 := by
  by_cases h : D = 0
  · simp [nearest,h]
  · unfold nearest
    apply Int.ediv_eq_zero_of_lt <;> omega

theorem coeffs_on (A : Rows n) (T : Mask n) (x : V n) : On T (coeffs A T x) := by
  intro j hj
  rw [coeffs,co_on A T x j hj,zero_nearest]

theorem coeffs_error (ha : A.det ≠ 0) (T : Mask n) (x : V n) (i : J n) :
    2 * (co A T x i - volume A T * coeffs A T x i).natAbs ≤ (volume A T).toNat := by
  have hp := volume_pos ha T
  have he := nearest_error (co A T x i) (M := (volume A T).toNat) (by omega)
  rwa [Int.toNat_of_nonneg hp.le] at he

theorem co_slide_small (ha : A.det ≠ 0) (hi : i ∉ S) (hj : j ∉ S) (hne : j ≠ i) :
    let C := slide A j (coeffs A (insert i S) (A j))
    2 * (co C (insert i S) (C j) i).natAbs ≤ (volume A (insert i S)).toNat := by
  dsimp
  rw [co_slide ha hi hj hne (coeffs_on _ _ _)]
  exact coeffs_error ha _ _ _

end RCost.Lattice

end

/-
Prefix notation and relabeling of rows by an adjacent transposition.
The indices of slots are zero-based, and argument k of a prefix is
the number of rows included.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress

variable {n : ℕ} {A : Rows n}

def seg (n k : ℕ) : Mask n := Finset.univ.filter fun i => i.val < k

@[simp] theorem mem_seg {i : J n} {k : ℕ} : i ∈ seg n k ↔ i.val < k := by
  simp [seg]

@[simp] theorem seg_empty (n : ℕ) : seg n 0 = ∅ := by ext; simp

theorem seg_insert (i : J n) : seg n (i.val+1) = insert i (seg n i.val) := by
  ext j
  rw [mem_seg,Finset.mem_insert,mem_seg,← Fin.val_inj]
  omega

theorem seg_all (n : ℕ) : seg n (n+1) = Finset.univ := by
  ext j
  simp [j.isLt]

def vol (A : Rows n) (k : ℕ) : ℤ := volume A (seg n k)

theorem vol_pos (ha : A.det ≠ 0) (k : ℕ) : 0 < vol A k := volume_pos ha _

theorem vol_zero (A : Rows n) : vol A 0 = 1 := by rw [vol,seg_empty,volume_empty]

theorem vol_last (A : Rows n) : vol A (n+1) = A.det^2 := by
  have h : gram A Finset.univ = A * Aᵀ := by
    ext i j
    simp [gram,mul_apply,dotProduct]
  rw [vol,seg_all,volume,h,det_mul,det_transpose,pow_two]

theorem vol_first (ha : A.det ≠ 0) : vol A 1 = A 0 ⬝ᵥ A 0 := by
  change vol A ((0 : J n).val+1) = _
  rw [vol,seg_insert,volume_insert (by simp) (volume_pos ha _).ne']
  simp [ray_empty]

def flipRows (A : Rows n) (u : Fin n) : Rows n :=
  A.submatrix (Equiv.swap u.castSucc u.succ) id

theorem volume_flip {S T : Mask n} (A : Rows n) (u : Fin n)
    (h : ∀ i, i ∈ S ↔ Equiv.swap u.castSucc u.succ i ∈ T) :
    volume (flipRows A u) S = volume A T := by
  let e := Equiv.swap u.castSucc u.succ
  have he : gram (flipRows A u) S = (gram A T).submatrix e e := by
    ext i j
    rw [submatrix_apply]
    simp only [gram,of_apply,h i,h j,flipRows,submatrix,e,Equiv.apply_eq_iff_eq]
    rfl
  rw [volume,volume,he,det_submatrix_equiv_self]

theorem vol_flip_of_ne (A : Rows n) (u : Fin n) (k : ℕ) (hk : k ≠ u.val+1) :
    vol (flipRows A u) k = vol A k := by
  apply volume_flip
  intro i
  by_cases h : i = u.castSucc
  · subst i
    simp only [Equiv.swap_apply_left,mem_seg,Fin.val_castSucc,Fin.val_succ]
    omega
  by_cases g : i = u.succ
  · subst i
    simp only [Equiv.swap_apply_right,mem_seg,Fin.val_castSucc,Fin.val_succ]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne h g]

theorem vol_flip (A : Rows n) (u : Fin n) :
    vol (flipRows A u) (u.val+1) = volume A (insert u.succ (seg n u.val)) := by
  apply volume_flip
  intro i
  have hne : u.castSucc ≠ u.succ := fun h =>
    Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val h)
  by_cases h : i = u.castSucc
  · subst i
    simp
  by_cases g : i = u.succ
  · subst i
    simp [hne]
  rw [Equiv.swap_apply_of_ne_of_ne h g,Finset.mem_insert,mem_seg,mem_seg]
  have hh := mt Fin.ext h
  change i.val ≠ u.val at hh
  simp only [g,false_or]
  omega

end RCost.Lattice

end

/-
One test on rounded data. The decision is the comparison of two
positive integer determinants, and remains independent of any direct
computation of the adjacent coefficient or of the potential.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress

variable {n : ℕ} {A : Rows n} {u : Fin n}

def rounded (A : Rows n) (u : Fin n) :=
  slide A u.succ (coeffs A (seg n (u.val+1)) (A u.succ))

def trial (A : Rows n) (u : Fin n) := flipRows (rounded A u) u

def adjacent (A : Rows n) (u : Fin n) :=
  co (rounded A u) (seg n (u.val+1)) (rounded A u u.succ) u.castSucc

def Bad (A : Rows n) (u : Fin n) : Prop :=
  4 * vol (trial A u) (u.val+1) < 3 * vol A (u.val+1)

theorem round_det (A : Rows n) (u : Fin n) : (rounded A u).det = A.det :=
  slide_det A (coeffs_on A _ _ u.succ (by simp))

theorem vol_rounded (A : Rows n) (u : Fin n) (k : ℕ) :
    vol (rounded A u) k = vol A k := by
  apply volume_slide A (coeffs_on A _ _ u.succ (by simp))
  intro h j hj
  apply coeffs_on
  simp only [mem_seg,Fin.val_succ] at *
  omega

theorem vol_trial_ne (A : Rows n) (u : Fin n) (k : ℕ) (hk : k ≠ u.val+1) :
    vol (trial A u) k = vol A k := by
  rw [trial,vol_flip_of_ne _ _ _ hk,vol_rounded]

theorem vol_trial_last (A : Rows n) (u : Fin n) :
    vol (trial A u) (n+1) = vol A (n+1) :=
  vol_trial_ne _ _ _ (by omega)

theorem trial_det (ha : A.det ≠ 0) (u : Fin n) : (trial A u).det ≠ 0 := by
  have h := vol_pos ha (n+1)
  rw [← vol_trial_last A u,vol_last] at h
  intro hc
  simp [hc] at h

theorem trial_reduced (ha : A.det ≠ 0) (u : Fin n) :
    2 * (adjacent A u).natAbs ≤ (vol A (u.val+1)).toNat := by
  have h := co_slide_small (S := seg n u.val) (i := u.castSucc) (j := u.succ)
    ha (by simp) (by simp) (by intro e; have hh := congrArg Fin.val e; simp at hh)
  rw [← show seg n (u.val+1) = insert u.castSucc (seg n u.val) from seg_insert u.castSucc] at h
  exact h

theorem trial_identity (ha : A.det ≠ 0) (u : Fin n) :
    vol A (u.val+1) * vol (trial A u) (u.val+1) =
      vol A u.val * vol A (u.val+2) + (adjacent A u)^2 := by
  have hr : (rounded A u).det ≠ 0 := by rwa [round_det]
  have h := adjacent_identity (S := seg n u.val) (i := u.castSucc) (j := u.succ)
    hr (by simp) (by simp) (by intro e; have hh := congrArg Fin.val e; simp at hh)
  rw [← show seg n (u.val+1) = insert u.castSucc (seg n u.val) from seg_insert u.castSucc,← show seg n (u.val+2) = insert u.succ (seg n (u.val+1)) from seg_insert u.succ] at h
  change vol (rounded A u) (u.val+1) * volume (rounded A u) (insert u.succ (seg n u.val)) =
    vol (rounded A u) u.val * vol (rounded A u) (u.val+2) + (adjacent A u)^2 at h
  rw [vol_rounded,vol_rounded,vol_rounded] at h
  rw [trial,vol_flip]
  exact h

end RCost.Lattice

end

/-
The same arithmetic comparison gives a potential drop in the updating
case and the reduced Gram inequalities in the stationary case.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress

variable {n : ℕ} {A : Rows n} {u : Fin n}

def D (A : Rows n) (k : ℕ) := (vol A k).toNat

def amounts (ha : A.det ≠ 0) : Positive n where
  D := D A
  pos k _ := by have hh := vol_pos ha k; unfold D; omega

theorem cast_D (ha : A.det ≠ 0) (k : ℕ) : (D A k : ℤ) = vol A k :=
  Int.toNat_of_nonneg (vol_pos ha k).le

theorem cast_square (z : ℤ) : ((z.natAbs^2 : ℕ) : ℤ) = z^2 := by
  rw [Nat.cast_pow]
  rcases Int.natAbs_eq z with h|h
  · exact congrArg (·^2) h.symm
  · exact (show (z.natAbs : ℤ)^2 = (-↑z.natAbs)^2 by ring).trans (congrArg (·^2) h).symm

theorem division (ha : A.det ≠ 0) (u : Fin n) :
    D A (u.val+1) * D (trial A u) (u.val+1) =
      D A u.val * D A (u.val+2) + (adjacent A u).natAbs^2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,cast_square,cast_D ha,cast_D (trial_det ha u),
    cast_D ha,cast_D ha]
  exact trial_identity ha u

theorem bad_iff (ha : A.det ≠ 0) (u : Fin n) :
    Bad A u ↔ 4 * (D A u.val * D A (u.val+2) + (adjacent A u).natAbs^2) <
      3 * D A (u.val+1)^2 := by
  have hd : 0 < D A (u.val+1) := by have hh := vol_pos ha (u.val+1); unfold D; omega
  rw [← division ha u,pow_two,Nat.mul_left_comm,Nat.mul_left_comm 3,
    Nat.mul_lt_mul_left hd,← Int.ofNat_lt]
  simp only [Nat.cast_mul,Nat.cast_ofNat,cast_D ha,cast_D (trial_det ha u),Bad]

theorem contract (ha : A.det ≠ 0) (h : Bad A u) :
    4*(amounts (trial_det ha u)).value ≤ 3*(amounts ha).value := by
  apply Swap.drop (i := u.val+1) (e := (adjacent A u).natAbs)
  refine ⟨Nat.succ_pos _,u.isLt,?_,division ha u,(bad_iff ha u).mp h⟩
  intro k hk
  exact congrArg Int.toNat (vol_trial_ne A u k hk).symm

def Stable (A : Rows n) := ∀ u, ¬ Bad A u

def finish {T : ℕ} (ha : A.det ≠ 0) (h : Stable A) (hl : D A (n+1) = T^(2*n)) :
    Gram n T where
  D := D A
  e i := if hi : i < n then adjacent A ⟨i,hi⟩ else 0
  zero := by rw [D,vol_zero];rfl
  pos := (amounts ha).pos
  last := hl
  reduced i hi := by
    rw [dif_pos hi]
    exact trial_reduced ha ⟨i,hi⟩
  test i hi := by
    rw [dif_pos hi]
    exact le_of_not_gt (fun hh => h ⟨i,hi⟩ ((bad_iff ha _).mpr hh))

end RCost.Lattice

end

/-
Magnitude estimates over the integers. The padded volume of an
arbitrary set is bounded by a product of squared row bounds.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress

variable {n R : ℕ} {A : Rows n} {x : V n} {S : Mask n}

def Box (A : Rows n) (R : ℕ) := ∀ i j, (A i j).natAbs ≤ R

def square (x : V n) : ℕ := ∑ i, (x i).natAbs^2

theorem cast_norm (x : V n) : (square x : ℤ) = x ⬝ᵥ x := by
  simp only [square,Nat.cast_sum,cast_square]
  simp only [pow_two,dotProduct]

theorem square_bound (hx : ∀ j, (x j).natAbs ≤ R) : square x ≤ (n+1)*R^2 := by
  calc
    _ ≤ ∑ _ : J n, R^2 := Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hx j) _
    _ = _ := by simp [J]

theorem square_at (x : V n) (i : J n) : (x i).natAbs^2 ≤ square x :=
  Finset.single_le_sum (f := fun j => (x j).natAbs^2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem ray_small (ha : A.det ≠ 0) (S : Mask n) (hx : ∀ j, (x j).natAbs ≤ R) (i : J n) :
    (ray A S x i).natAbs ≤ (volume A S).toNat * (n+1) * R := by
  have hv := volume_pos ha S
  have hsq : square (ray A S x) ≤ (volume A S).toNat^2 * square x := by
    rw [← Int.ofNat_le]
    simp only [Nat.cast_mul,Nat.cast_pow,cast_norm,Int.toNat_of_nonneg hv.le]
    rw [ray_norm,pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ray_upper hv x) hv.le
  have hm : (n+1) ≤ (n+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have he : (ray A S x i).natAbs^2 ≤ ((volume A S).toNat * (n+1) * R)^2 := by
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
    exact (square_at _ _).trans (hsq.trans (Nat.mul_le_mul_left _
      ((square_bound hx).trans (Nat.mul_le_mul_right _ hm))))
  exact le_of_not_gt fun h => (not_lt_of_ge he) (Nat.pow_lt_pow_left h (by decide))

theorem volume_bound (ha : A.det ≠ 0) (h : Box A R) (S : Mask n) :
    (volume A S).toNat ≤ ((n+1)*R^2)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [volume_empty]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ]
    apply le_trans _ (Nat.mul_le_mul ih (square_bound (h i)))
    have hv := volume_pos ha S
    rw [← Int.ofNat_le]
    simp only [Nat.cast_mul,Int.toNat_of_nonneg (volume_pos ha _).le,cast_norm]
    rw [volume_insert hi hv.ne']
    exact ray_upper hv _

end RCost.Lattice

end

/-
The rounded update can increase the largest entry only by a factor
of twice the dimension. The proof uses the projection estimate and
the separate rounding error in every integer coefficient.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress

variable {n R D₀ : ℕ} {A : Rows n} {x b : V n}

theorem sum_abs (f : J n → ℤ) (S : Mask n) :
    (∑ j ∈ S, f j).natAbs ≤ ∑ j ∈ S, (f j).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem combination (h : Box A R) (hb : ∀ j, (b j).natAbs ≤ D₀) (i : J n) :
    ((b ᵥ* A) i).natAbs ≤ D₀ * (n+1) * R := by
  change (∑ j, b j * A j i).natAbs ≤ _
  calc
    _ ≤ ∑ j, (b j * A j i).natAbs := sum_abs _ _
    _ ≤ ∑ _ : J n, D₀*R := by
      apply Finset.sum_le_sum
      intro j _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hb j) (h j i)
    _ = _ := by simp [J];ring

theorem row_scaled (A : Rows n) (T : Mask n) (x q : V n) :
    volume A T • (x - q ᵥ* A) =
      ray A T x + (co A T x - volume A T • q) ᵥ* A := by
  rw [ray,smul_sub,sub_vecMul,smul_vecMul]
  abel

theorem row_size (ha : A.det ≠ 0) (h : Box A R) (T : Mask n)
    (hx : ∀ j, (x j).natAbs ≤ R) (i : J n) :
    ((x - coeffs A T x ᵥ* A) i).natAbs ≤ 2 * (n+1) * R := by
  let c := co A T x - volume A T • coeffs A T x
  have hc : ∀ j, (c j).natAbs ≤ (volume A T).toNat := by
    intro j
    have hq := coeffs_error ha T x j
    simp only [c,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    omega
  have hv := volume_pos ha T
  have hv' : 0 < (volume A T).natAbs := by omega
  apply Nat.le_of_mul_le_mul_left _ hv'
  rw [← Int.natAbs_mul,← smul_eq_mul,← Pi.smul_apply,row_scaled]
  refine (Int.natAbs_add_le _ _).trans ?_
  refine (Nat.add_le_add (ray_small ha T hx i) (combination h hc i)).trans ?_
  rw [show (volume A T).natAbs = (volume A T).toNat by omega]
  exact le_of_eq (by ring)

theorem trial_size (ha : A.det ≠ 0) (h : Box A R) (u : Fin n) :
    Box (trial A u) (2 * (n+1) * R) := by
  have hh : Box (rounded A u) (2 * (n+1) * R) := by
    intro i j
    by_cases he : i = u.succ
    · subst i
      rw [rounded,slide_at]
      exact row_size ha h _ (h _) j
    · rw [rounded,slide_away A he]
      exact (h i j).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by decide) (Nat.succ_pos _)))
  exact fun i j => hh _ j

end RCost.Lattice

end
