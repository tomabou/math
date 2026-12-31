import Rank2.Reach.Seek

/-! The column-growing argument. Successful probes strictly enlarge
the range. An exhaustive negative answer is an identity certificate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix (Line m) (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K}
local notation "T" => Line m
open Internal
open Code Elim
variable {Y Z P : Matrix (Line m) (Line m) K} {U : Matrix (Line m) Unit K}
    {k : Line m} {r : ℕ} {z : Fin d → K} {f : Line m → Fin m → K}

theorem captured (h : Samples B D Y f) {L : Matrix I T K} (hs : Silent L B D) : L*Y = 0 := by
  ext p q
  obtain ⟨hr,hq⟩ := h q
  rcases hq with he|⟨j,he⟩
  · change (L *ᵥ Y.col q) p = 0
    rw [he,mulVec_zero]; rfl
  · change (L *ᵥ Y.col q) p = 0
    rw [he]
    change (L * (res B (scales (f q)) * D)) p j = 0
    rw [← Matrix.mul_assoc,hs.onPoint hr]; rfl

def put (Y : Matrix T T K) (k : T) (U : Matrix T Unit K) : Matrix T T K :=
  Matrix.of fun i j => if j=k then U i () else Y i j

omit [Field K] in
theorem put_eq (Y : Matrix T T K) (k : T) (U : Matrix T Unit K) :
    (put Y k U).col k = U.col () := by funext i; simp [put]

omit [Field K] in
theorem put_ne {j : T} (h : j ≠ k) (Y : Matrix T T K) (U : Matrix T Unit K) :
    (put Y k U).col j = Y.col j := by funext i; simp [put,h]

theorem samples_put (h : Samples B D Y f) (ha : Found z A B D y U) (k : T) :
    Samples B D (put Y k U) (Function.update f k y) := by
  intro i
  by_cases hi : i = k
  · subst i
    rw [Function.update_self,put_eq]
    rcases ha with ⟨rfl,rfl,_⟩|⟨_,hr,⟨j,rfl⟩,_⟩
    · exact ⟨origin_regular _,Or.inl rfl⟩
    · exact ⟨hr,Or.inr ⟨j,rfl⟩⟩
  · rw [Function.update_of_ne hi,put_ne hi]
    exact h i

theorem contains_col (Y : Matrix T T K) (k : T) : Y.col k ∈ Y.mulVecLin.range :=
  ⟨Pi.single k 1,Matrix.mulVec_single_one Y k⟩

theorem range_put (hz : Y.col k = 0) (U : Matrix T Unit K) :
    Y.mulVecLin.range ≤ (put Y k U).mulVecLin.range := by
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  by_cases hj : j=k
  · subst j; rw [hz]; exact Submodule.zero_mem _
  · rw [← put_ne hj Y U]; exact contains_col .. 

theorem left_of_range_le {L : Matrix I T K}
    (he : Y.mulVecLin.range ≤ Z.mulVecLin.range) (hz : L*Z = 0) : L*Y = 0 := by
  ext i j
  obtain ⟨v,hv⟩ := he (contains_col Y j)
  change (L *ᵥ Y.col j) i = 0
  rw [← hv,mulVecLin_apply,mulVec_mulVec,hz,zero_mulVec]; rfl

theorem full (h : Samples B D Y f) (he : Fintype.card T ≤ Y.rank) : TestMatrix B D Y := by
  have hu : Y.mulVecLin.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact Nat.le_antisymm (Matrix.rank_le_card_width _) he
  intro I L
  refine ⟨fun hl => ?_,captured h⟩
  have hv : L * (1 : Matrix T T K) = 0 := left_of_range_le (by rw [hu]; exact le_top) hl
  rw [Matrix.mul_one] at hv
  subst L
  simp [Silent,Matrix.map_zero]

def projector (Y P : Matrix T T K) := 1-Y*P

theorem kills (hp : Pivot Y r P) : projector Y P * Y = 0 := by
  rw [projector,Matrix.sub_mul,Matrix.one_mul,hp.exact,sub_self]

theorem Silent.compose (hs : Silent A B D) (L : Matrix I T K) : Silent (L*A) B D := by
  unfold Silent at *
  dsimp only at *
  rw [Matrix.mul_assoc] at hs
  rw [Matrix.map_mul,Matrix.mul_assoc,Matrix.mul_assoc,hs,Matrix.mul_zero]

theorem project_test (h : Samples B D Y f) (hs : Silent (projector Y P) B D) :
    TestMatrix B D Y := by
  intro I L
  refine ⟨fun hl => ?_,captured h⟩
  have he : L*projector Y P = L := by
    rw [projector,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hl,Matrix.zero_mul,sub_zero]
  rw [← he]
  exact hs.compose L


theorem rank_grow (hz : Y.col k = 0) (hp : Pivot Y r P) (hu : projector Y P * U ≠ 0) :
    Y.rank < (put Y k U).rank := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (range_put hz _) fun h => hu ?_
  have he := left_of_range_le h (kills hp)
  ext i ⟨⟩
  change (projector Y P *ᵥ U.col ()) i = 0
  rw [← put_eq Y k]
  exact congrArg (fun M : Matrix T T K => M i k) he

theorem progress {n : ℕ} (hs : Samples B D Y f) (hz : Y.col k = 0) (hp : Pivot Y r P)
    (he : Found z (projector Y P) B D y U) (hq : TestMatrix B D Y ∨ n ≤ Y.rank) :
    TestMatrix B D (put Y k U) ∨ n+1 ≤ (put Y k U).rank := by
  have hc : TestMatrix B D Y → TestMatrix B D (put Y k U) := by
    intro ht I L
    exact ⟨fun h => (ht I L).mp (left_of_range_le (range_put hz U) h),
      captured (samples_put hs he k)⟩
  rcases hq with ht|hr
  · exact Or.inl (hc ht)
  rcases he with ⟨_,_,h⟩|⟨_,_,_,hu⟩
  · exact Or.inl (hc (project_test hs h))
  · exact Or.inr (Nat.lt_of_le_of_lt hr (rank_grow hz hp hu))

end Rank2.Reach
