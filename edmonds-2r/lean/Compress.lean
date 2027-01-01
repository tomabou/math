import Extension

/-! # Compressing a witness to any three distinct values

The proof replaces coordinates one at a time, never decreasing rank.
This works over the base field whenever three distinct values are available.
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank
variable {I F Y Z : Type*} [Field F]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

theorem small_perturb [FiniteDimensional F Y] (M B : Y →ₗ[F] Z) (rb : rk B ≤ 2) :
    ExceptAtMost 2 (fun t : F => rk M ≤ rk (M+t • B)) := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective M.rangeRestrict
    M.range_rangeRestrict
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective M.range.subtype
    (LinearMap.ker_eq_bot.mpr M.range.subtype_injective)
  obtain ⟨u,v,h⟩ := rankTwoFactors B rb
  let T := v ∘ₗ r ∘ₗ l ∘ₗ u
  obtain ⟨g,_,dg,_,ok,_⟩ := curveInverse (1 : Module.End F (V F)) T
  have ne := (ok 0).mp (by simp)
  have d : Module.finrank F (V F) = 2 := by simp [V,Module.finrank_prod]
  rw [d] at dg
  apply (dg.nz ne).mono
  intro t ht
  have k := (ok t).mpr ht
  rw [LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot'] at k
  have inj : Function.Injective ((M+t • B) ∘ₗ r) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    have e : y + t • l (u (v (r y))) = 0 := by
      have z := congrArg l hy
      rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,
          map_smul,map_zero] at z
      have f : M (r y) = M.range.subtype y :=
        congrArg Subtype.val (LinearMap.congr_fun hr y)
      have eq : l (M.range.subtype y) = y := LinearMap.congr_fun hl y
      rw [f,eq] at z
      rwa [h]
    have w : v (r y) = 0 := by
      apply k
      have w := congrArg (v ∘ₗ r) e
      rw [map_add,map_smul,map_zero] at w
      exact w
    rw [w,map_zero,map_zero,smul_zero,add_zero] at e
    exact e
  unfold rk
  rw [← LinearMap.finrank_range_of_inj inj]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

variable {J K : Type*} [Fintype K] [DecidableEq K] [Fintype I]

theorem perturb_matrix (M B : Matrix J K F) (rb : B.rank ≤ 2) :
    ExceptAtMost 2 (fun t : F => M.rank ≤ (M+t • B).rank) := by
  simp only [rank_eq,map_add,map_smul] at rb ⊢
  exact small_perturb _ _ rb

omit [Fintype K] [DecidableEq K] in
theorem coord_value [DecidableEq I] (A : Matrix J K F) (B : I → Matrix J K F)
    (x : I → F) (i : I) (t : F) :
    value A B (x + axisX i t) = value A B x + t • B i := by
  simp only [value,Pi.add_apply,add_smul,Finset.sum_add_distrib,← add_assoc]
  have h : (∑ k, axisX i t k • B k) = t • B i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [h]

theorem compress (A : Matrix J K F) (B : I → Matrix J K F) (r : ∀ i, (B i).rank ≤ 2)
    (x : I → F) (D : Finset F) (big : 2 < D.card) :
    ∃ y, (∀ i, y i ∈ D) ∧ (value A B x).rank ≤ (value A B y).rank := by
  classical
  suffices aux : ∀ s : Finset I, ∃ y, (∀ i ∈ s, y i ∈ D) ∧
      (value A B x).rank ≤ (value A B y).rank by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x,by simp,le_rfl⟩
  | @insert i s _ ih =>
    obtain ⟨y,hy,le⟩ := ih
    have dc : 2 < (D.image (fun t => t - y i)).card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
      exact big
    obtain ⟨z,hz,rz⟩ := (perturb_matrix (value A B y) (B i) (r i)).find dc
    obtain ⟨t,td,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨y + axisX i (t - y i),?_,?_⟩
    · intro j hj
      by_cases eq : j = i
      · subst j
        simpa using td
      · simpa [eq] using hy j ((Finset.mem_insert.mp hj).resolve_left eq)
    · rw [coord_value]
      exact le.trans rz

variable [Fintype J]

omit [DecidableEq K] in
theorem value_map {L : Type*} [Field L] (f : F →+* L) (A : Matrix J K F)
    (B : I → Matrix J K F) (x : I → F) :
    (value (A.map f) (fun i => (B i).map f) (f ∘ x)).rank = (value A B x).rank := by
  rw [← rank_map (value A B x) f]
  congr 1
  ext i j
  simp [value,Matrix.sum_apply,Matrix.map_apply,smul_eq_mul]

theorem maximum_on_three (A : Matrix J K F) (B : I → Matrix J K F)
    (r : ∀ i, (B i).rank ≤ 2) (D : Finset F) (big : 2 < D.card) :
    ∃ y, (∀ i, y i ∈ D) ∧ (value A B y).rank = commRank (pencilMatrix A B) := by
  classical
  letI := infiniteAux F
  let f := constants F
  let E := D.image f
  have dc : 2 < E.card := by
    rw [show E = D.image f from rfl,Finset.card_image_of_injective _ f.injective]
    exact big
  have r' (i : I) : ((B i).map f).rank ≤ 2 := by rw [rank_map]; exact r i
  obtain ⟨x,hx⟩ := comm_attained (pencilMatrix (A.map f) (fun i => (B i).map f))
  rw [pencil_at,comm_pencil] at hx
  obtain ⟨w,hw,le⟩ := compress (A.map f) (fun i => (B i).map f) r' x E dc
  have ex (i : I) : ∃ y ∈ D, f y = w i := Finset.mem_image.mp (hw i)
  choose y hy ey using ex
  have eq : f ∘ y = w := funext ey
  refine ⟨y,hy,le_antisymm ?_ ?_⟩
  · rw [← pencil_at]
    exact point_le_comm _ _
  · rw [← hx,← value_map f,eq]
    exact le

end SymbolicRank

#print axioms SymbolicRank.compress
#print axioms SymbolicRank.maximum_on_three

