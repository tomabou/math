import Rank2.Forest.ExteriorSpace

/-! Exact sparse pivot criterion for the third table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Atlas
open Internal Space

variable {m : ℕ} {I H J T K : Type} [Field K] [Fintype H]
    {F : Atlas m H} {C : Mid m K} {b : Right m K}
    {R : Matrix (Line m) J K} {Y : Matrix I (Line m) K}
    {e : I → Line m} {p : T → Line m}

def crossTable (F : Atlas m H) (C : Mid m K) (b : Right m K) (j : F.Chosen) :=
  take (F.set j) (Space.residual b (F.inPivot j) (C * F.Q C b))

theorem Valid.cross_zero (h : F.Valid C b R) (j : F.Chosen) :
    F.exteriorTable C b j = 0 ↔ cut (Space.block (F.set j)) (F.crossTable C b j) = 0 := by
  rw [cut_zero_iff]
  constructor
  · intro he i r hr
    have hz := congrArg (fun M => M i.val r) he
    have hs : F.set j r.1 = false := hr
    rw [h.exterior_entry,Matrix.zero_apply] at hz
    simp only [i.property,hs,Bool.not_false,Bool.and_self,↓reduceIte] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (h.input j).2)
  · intro he
    ext i r
    rw [h.exterior_entry,Matrix.zero_apply]
    split
    · rename_i hn
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hn
      exact mul_eq_zero_of_right _ (he ⟨i,hn.1⟩ r hn.2)
    · rfl
theorem Valid.third_pivots [DecidableEq I] [Fintype I] [Fintype T]
    (h : F.Valid C b R) (j : F.Chosen)
    (hm : Matches (Space.block (F.set j)) Y (F.crossTable C b j))
    (hr : Reduced e Y) (hp : Space.Hits (supplement (Space.block (F.set j)) e Y) p) :
    F.exteriorTable C b j = 0 ↔
      (cut (Space.block (F.set j)) (F.crossTable C b j)).submatrix id e = 0 ∧
      (cut (Space.block (F.set j)) (F.crossTable C b j)).submatrix id p = 0 :=
  (h.cross_zero j).trans (hm.test hr hp)

end Rank2.Forest.Atlas
