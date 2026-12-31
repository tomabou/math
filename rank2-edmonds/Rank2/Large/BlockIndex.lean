import Rank2.Large.Passive

/-! Compact coordinates of a set of whole blocks. The ordering is
the increasing input-label order, with the two slots left together. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer Pencil Finset
variable {m : ℕ} {K F I J : Type} [Field K] [Field F] {S D : Finset (Fin m)}

def coords (S : Finset (Fin m)) : Finset (Line m) := S ×ˢ univ

@[simp] theorem in_coords (S : Finset (Fin m)) (i : Line m) :
    i ∈ coords S ↔ i.1 ∈ S := by simp [coords]

@[simp] theorem coords_size (S : Finset (Fin m)) : (coords S).card = S.card*2 := by
  simp [coords]

theorem coords_le (h : S ⊆ D) : coords S ⊆ coords D :=
  fun _ hi => (in_coords _ _).mpr (h ((in_coords _ _).mp hi))

def boolSet (S : Finset (Fin m)) : Support m := fun i => decide (i ∈ S)

def proj (K : Type) [Field K] (S : Finset (Fin m)) := Reach.mask (boolSet S) K

theorem proj_apply (S : Finset (Fin m)) (i j : Line m) :
    proj K S i j = if i.1 ∈ S then (1 : Matrix (Line m) (Line m) K) i j else 0 := by
  by_cases h : i = j <;> simp [proj,Reach.mask,boolSet,Matrix.one_apply,h]

theorem proj_mul (S : Finset (Fin m)) (A : Matrix (Line m) I K) (i : Line m) (j : I) :
    (proj K S * A) i j = if i.1 ∈ S then A i j else 0 := by
  rw [proj,Reach.mask,Matrix.diagonal_mul]
  by_cases h : i.1 ∈ S <;> simp [boolSet,h]

theorem mul_proj (S : Finset (Fin m)) (A : Matrix I (Line m) K) (i : I) (j : Line m) :
    (A * proj K S) i j = if j.1 ∈ S then A i j else 0 := by
  rw [proj,Reach.mask,Matrix.mul_diagonal]
  by_cases h : j.1 ∈ S <;> simp [boolSet,h]

theorem proj_map (S : Finset (Fin m)) (f : K →+* F) : (proj K S).map f = proj F S := by
  ext i j
  by_cases h : i = j <;> by_cases g : i.1 ∈ S <;> simp [proj_apply,h,g]

theorem proj_square (S : Finset (Fin m)) : proj K S * proj K S = proj K S := by
  ext i j
  rw [proj_mul,proj_apply]; split <;> rfl

def number (S : Finset (Fin m)) := S.orderEmbOfFin (k := S.card) rfl

theorem number_mem (S : Finset (Fin m)) (i : Fin S.card) : number S i ∈ S :=
  S.orderEmbOfFin_mem _ _

theorem number_onto {i : Fin m} (hi : i ∈ S) : ∃ j, number S j = i := by
  change i ∈ Set.range (number S)
  rw [number,range_orderEmbOfFin]
  exact hi

def label (S : Finset (Fin m)) (i : Line S.card) : Line m :=
  (number S i.1,i.2)

theorem label_mem (S : Finset (Fin m)) (i : Line S.card) : (label S i).1 ∈ S :=
  number_mem S _

theorem label_inj (S : Finset (Fin m)) : Function.Injective (label S) :=
  fun _ _ h => Prod.ext ((number S).injective (congrArg Prod.fst h)) (congrArg (Prod.snd : Line m → Fin 2) h)

def axis (K : Type) [Field K] (S : Finset (Fin m)) : Matrix (Line S.card) (Line m) K :=
  (1 : Matrix (Line m) (Line m) K).submatrix (label S) id

theorem axis_mul (S : Finset (Fin m)) (A : Matrix (Line m) I K) :
    axis K S * A = A.submatrix (label S) id := by
  simpa only [axis,Matrix.submatrix_id_id,Matrix.one_mul] using
    (Matrix.submatrix_mul 1 A (label S) id id Function.bijective_id).symm

theorem mul_axis (S : Finset (Fin m)) (A : Matrix I (Line m) K) :
    A * (axis K S)ᵀ = A.submatrix id (label S) := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,axis_mul]
  rfl

theorem axis_map (S : Finset (Fin m)) (f : K →+* F) :
    (axis K S).map f = axis F S := by
  rw [axis,← Matrix.submatrix_map,Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

theorem axis_short (S : Finset (Fin m)) : axis K S * (axis K S)ᵀ = 1 := by
  rw [axis_mul]
  ext i j
  simp only [axis, Matrix.submatrix_apply, Matrix.transpose_apply,id_eq,Matrix.one_apply,
    (label_inj S).eq_iff]
  simp [eq_comm]

theorem axis_long (S : Finset (Fin m)) : (axis K S)ᵀ * axis K S = proj K S := by
  ext i j
  rw [proj_apply]
  by_cases hi : i.1 ∈ S
  · obtain ⟨u,hu⟩ := number_onto hi
    have he : label S (u,i.2) = i := Prod.ext hu rfl
    have hs : axis K S * ((axis K S)ᵀ * axis K S) = axis K S := by
      rw [← Matrix.mul_assoc,axis_short,Matrix.one_mul]
    rw [axis_mul] at hs
    have hf := congrFun (congrFun hs (u,i.2)) j
    change ((axis K S)ᵀ * axis K S) (label S (u,i.2)) j =
      (1 : Matrix (Line m) (Line m) K) (label S (u,i.2)) j at hf
    rw [he] at hf
    rw [ite_eq_left hi]; exact hf
  · rw [ite_eq_right hi,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hne : label S k ≠ i := fun h => hi (h ▸ label_mem S k)
    simp [axis,hne]

theorem axis_proj (S : Finset (Fin m)) : axis K S * proj K S = axis K S := by
  rw [← axis_long,← Matrix.mul_assoc,axis_short,Matrix.one_mul]

def localM (S : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) :=
  axis K S * C * (axis K S)ᵀ

def extendM (S : Finset (Fin m)) (C : Matrix (Line S.card) (Line S.card) K) :=
  (axis K S)ᵀ * C * axis K S

theorem localM_eq (S : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) :
    localM S C = C.submatrix (label S) (label S) := by
  rw [localM,mul_axis,axis_mul]; rfl

theorem retract (S : Finset (Fin m)) (C : Matrix (Line S.card) (Line S.card) K) :
    localM S (extendM S C) = C := by
  rw [localM,extendM,← Matrix.mul_assoc,← Matrix.mul_assoc,axis_short,Matrix.one_mul,
    Matrix.mul_assoc,axis_short,Matrix.mul_one]

end Rank2.Large
