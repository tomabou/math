import Rank2.Large.Annihilator

/-! From a compact local test to a family of full-size columns.
The columns themselves are kept compact in the implementation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer Pencil Finset Submodule

variable {m : ℕ} {K F I J U V : Type} [Field K] [Field F]
  {C : Matrix (Line m) (Line m) K} {S : Finset (Fin m)}
  {R : Matrix (Line m) J K} {R' : Matrix (Line m) V K}
  {Y : Matrix (Line m) U K} {Y' : Matrix (Line m) I K}

def Determines (S : Finset (Fin m)) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (Y : Matrix (Line m) U K) :=
  ∀ (I : Type) (L : Matrix I (Line m) K), L*Y = 0 ↔ Passive L C R S

def Sampled (S : Finset (Fin m)) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (Y : Matrix (Line m) U K)
    (x : U → Fin m → K) :=
  ∀ u, Within S (x u) ∧ regular C (scales (x u)) ∧
    (Y.col u = 0 ∨ ∃ j, Y.col u = (res C (scales (x u)) * R).col j)

theorem determines_of_short {Z : Matrix (Line S.card) (Line S.card) K}
    (ht : Reach.TestMatrix (localM S C) (axis K S * R) Z) :
    Determines S C R ((axis K S)ᵀ * Z) := by
  intro I L
  rw [← Matrix.mul_assoc,ht,passive_short]

theorem samples_of_short {Z : Matrix (Line S.card) (Line S.card) K}
    {x : Line S.card → Fin S.card → K}
    (ht : Reach.Samples (localM S C) (axis K S * R) Z x) :
    Sampled S C R ((axis K S)ᵀ * Z) (fun i => inflate S (x i)) := by
  intro i
  obtain ⟨hr,hx⟩ := ht i
  have hs := extend_shift (of_regular hr)
  refine ⟨inflate_within _ _,hs.regular,?_⟩
  rw [col_mul_eq_mulVec_col,hs.res_eq]
  rcases hx with he|⟨j,hj⟩
  · exact Or.inl (by rw [he,Matrix.mulVec_zero])
  · refine Or.inr ⟨j,?_⟩
    rw [hj,← col_mul_eq_mulVec_col]
    simp only [extendM,Matrix.mul_assoc]

theorem Determines.relation [Fintype J] (h : Determines S C R Y)
    (h' : Determines S C R' Y') {B : Matrix J V K} (hB : R' = R*B) :
    ann Y ≤ ann Y' := by
  intro v hv
  rw [ann_row,h']
  rw [hB]
  exact ((h _ _).mp ((ann_row _ _).mp hv)).right B

theorem Determines.mono [Fintype J] [Fintype V] (h : Determines S C R Y)
    (h' : Determines S C R' Y') (hB : R'.mulVecLin.range ≤ R.mulVecLin.range) :
    ann Y ≤ ann Y' := by
  obtain ⟨B,hB⟩ := range_factor hB
  exact h.relation h' hB

theorem Determines.same [Fintype J] [Fintype V] (h : Determines S C R Y)
    (h' : Determines S C R' Y') (hB : R'.mulVecLin.range = R.mulVecLin.range) :
    ann Y = ann Y' :=
  le_antisymm (h.mono h' hB.le) (h'.mono h hB.ge)

theorem test_transfer [Fintype J] [Fintype V]
    {B : Matrix (Line S.card) (Line S.card) K}
    {Y : Matrix (Line S.card) (Line S.card) K}
    {R : Matrix (Line S.card) J K} {R' : Matrix (Line S.card) V K}
    (ht : Reach.TestMatrix B R Y) (he : R.mulVecLin.range = R'.mulVecLin.range) :
    Reach.TestMatrix B R' Y := by
  obtain ⟨A,hA⟩ := range_factor he.le
  obtain ⟨D,hD⟩ := range_factor he.ge
  intro I L
  rw [ht,← passive_all,← passive_all]
  constructor
  · intro h
    rw [hD]; exact h.right D
  · intro h
    rw [hA]; exact h.right A

theorem Sampled.probe {x : U → Fin m → K} (h : Sampled S C R Y x)
    {L : Matrix I (Line m) K} {u : U} (hn : (L*Y).col u ≠ 0) :
    Within S (x u) ∧ regular C (scales (x u)) ∧ L * res C (scales (x u)) * R ≠ 0 := by
  obtain ⟨hs,hr,hq⟩ := h u
  refine ⟨hs,hr,?_⟩
  intro he
  apply hn
  rw [col_mul_eq_mulVec_col]
  rcases hq with hz|⟨j,hj⟩
  · rw [hz,Matrix.mulVec_zero]
  · rw [hj,← col_mul_eq_mulVec_col,← Matrix.mul_assoc,he]
    rfl

end Rank2.Large
