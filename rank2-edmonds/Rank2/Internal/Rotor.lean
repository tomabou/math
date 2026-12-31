import Rank2.Internal.Spokes

/-! The two-dimensional leaf equation and the centre equation hold
for any scalar drive. This is useful before undoing the feedback. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil

variable {m : ℕ} {K L : Type} [Field K] [Field L] {i j k : Fin m}
    {W : Cells m K} {D : Frames m K} {h x : Fin m → K} {p c : K} {A : Mid m K}
    {u v : State m K}

theorem Hub.map (hh : Hub A k) (e : K →+* L) : Hub (A.map e) k := by
  refine ⟨?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [block_map,hh.zero,Matrix.map_zero _ (map_zero e)]
  · rw [block_map,hh.left _ hi,Matrix.map_one _ (map_zero e) (map_one e)]
  · rw [block_map,hh.right _ hi,Matrix.map_one _ (map_zero e) (map_one e)]

def mapC (e : K →+* L) (W : Cells m K) : Cells m L := fun i j => (W i j).map e

theorem adj_map (e : K →+* L) (M : Mat2 K) :
    (M.adjugate).map e = (M.map e).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem lower_map (e : K →+* L) : (lower : Mat2 K).map e = lower := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]

theorem Spokes.map (hw : Spokes W k D h A p) (e : K →+* L) :
    Spokes (mapC e W) k (mapFrames e D) (e ∘ h) (A.map e) (e p) := by
  refine ⟨hw.hub.map e,by simp [hw.van],fun i hi =>
    (map_ne_zero_iff e e.injective).mpr (hw.live i hi),?_,
    fun i => by simp [mapFrames,hw.fst],fun i => by simp [mapFrames,hw.snd],?_,
    fun i hi => ?_,fun i hi => ?_,fun i j hi hj => ?_⟩
  · intro i
    simpa only [mapFrames,Function.comp_apply,Matrix.det_fin_two,Matrix.map_apply,map_sub,map_mul]
      using congrArg e (hw.det i)
  · rw [mapC,hw.diag]; ext i j; by_cases he : i = j <;> simp [he]
  · rw [mapC,hw.inl _ hi,Matrix.map_mul,lower_map]; rfl
  · rw [mapC,hw.out _ hi,Matrix.map_neg _ (map_neg _),Matrix.map_mul,lower_map,adj_map]; rfl
  · rw [mapC,hw.body _ _ hi hj,Matrix.map_mul,Matrix.map_mul,adj_map,block_map]; rfl

def Driven (W : Cells m K) (u : State m K) (x : Fin m → K) (c : K) :=
  ∀ i, u i = x i • (c • src + ∑ j, W i j * u j)

def interior (D : Frames m K) (k : Fin m) (u : State m K) : State m K :=
  fun i => if i = k then 0 else (D i).adjugate * u i

def amp (x : Fin m → K) (h : Fin m → K) := fun i => h i * x i

def Responds (A : Mid m K) (v : State m K) (y : Fin m → K) (b : Col K) :=
  ∀ i, v i = y i • (b + ∑ j, block A i j * v j)

theorem drive (z : Col K) (c : K) : c • src + lower * z = column c (z 0 ()) := by
  ext i j; cases j
  fin_cases i <;> simp [column,src,lower,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem Spokes.source (hw : Spokes W k D h A p) (i : Fin m) : D i * src = src := by
  ext t j; fin_cases t <;> simp [Matrix.mul_apply,src,hw.fst,hw.snd]

theorem Spokes.responses (hw : Spokes W k D h A p) (hu : Driven W u x c) :
    Responds A (interior D k u) (amp x h) (column c (u k 0 ())) := by
  intro i
  by_cases hi : i = k
  · subst i; simp [amp,hw.van,interior]
  have he (j : Fin m) :
      W i j * u j = D i * (block A i j * interior D k u j) +
      if j = k then D i * (lower * u k) else (0 : Col K) := by
    by_cases hj : j = k
    · subst j; simp [hw.inl _ hi,interior,Matrix.mul_assoc]
    · simp [hw.body i j hi hj,interior,hj,Matrix.mul_assoc]
  have hs : u i = x i • (D i * (column c (u k 0 ()) + ∑ j, block A i j * interior D k u j)) := by
    conv_lhs => rw [hu i]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ← Matrix.mul_sum,← drive,Matrix.mul_add,Matrix.mul_smul,hw.source]
    abel
  rw [show interior D k u i = (D i).adjugate * u i by simp [interior,hi],hs,Matrix.mul_smul,
    ← Matrix.mul_assoc,Matrix.adjugate_mul,hw.det,Matrix.smul_mul,Matrix.one_mul,smul_smul]
  rw [amp,mul_comm (x i)]

theorem Spokes.hub_eq (hw : Spokes W k D h A p) (hu : Driven W u x c) :
    u k = x k • (c • src + (p • u k - lower * ∑ i, interior D k u i)) := by
  have he (j : Fin m) :
      W k j * u j = (if j = k then p • u k else 0) - lower * interior D k u j := by
    by_cases hj : j = k
    · subst j; simp [hw.diag,interior]
    · simp [hw.out _ hj,interior,hj,Matrix.mul_assoc]
  conv_lhs => rw [hu k]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Matrix.mul_sum]

theorem Spokes.project (hw : Spokes W k D h A p) (u : State m K) :
    (∑ i, u i 1 ()) = u k 1 () + (∑ i, interior D k u i) 1 () := by
  have ha : (∑ i, if i = k then u k 1 () else 0) = u k 1 () := by simp
  rw [Matrix.sum_apply,← ha]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · subst i; simp [interior]
  · simp [interior,hi,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hw.fst,hw.snd]

end Rank2.Internal.Star
