import Rank2.Prime.ParityBasic
import Rank2.Prime.ParityPad

/-! Compute the full-sized padded pivot and the selected columns in the
original addressing. Neither array requires compaction or a sorting oracle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I]
    [Fintype I] [Fintype J] {g : Gauge K} {n h b : ℕ} {X : Matrix I I K}
    {U : Matrix I J K}

def maskedRows (I J : Type) [Fintype I] [Fintype J] :
    Code (Both (Mat I J) (Tags I)) (Mat I J) :=
  .matrix fun i j => .cond (.atIdx .snd i) (.get .fst i j) (.lit false)

def padded (I : Type) [Fintype I] [DecidableEq I] :
    Code (Both (Mat I I) (Tags I)) (Mat I I) :=
  .matrix fun i j => .cond (.atIdx .snd i)
    (.cond (.atIdx .snd j) (.get .fst i j) (.lit false)) (.lit (decide (i=j)))

theorem masked_ok (hu : Small g b U) (s : I → Bool) (hn : 0 < n)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    Cost g (maskedRows I J) (U,s) (proj s * U : Matrix I J K) (13*(n*n)) (b+2) := by
  refine Cost.weaken (Cost.matrix (w:=7) fun i j => ?_) (Code.area hn hi hj (by decide)) le_rfl
  have hs : Cost g (.atIdx .snd i : Code (Both (Mat I J) (Tags I)) Flag)
      (U,s) (s i) 2 0 := ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩
  rw [proj,Matrix.diagonal_mul,switch]
  refine Cost.weaken (Cost.cond (w':=4) (h':=b+2) hs ?_) le_rfl (by omega)
  split
  · rw [one_mul]
    exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,(hu i j).trans (by omega)⟩
  · rw [zero_mul]
    exact (Cost.lit _ _ false).weaken (by decide) (by omega)

omit [Fintype J] in
theorem padded_ok (hx : Small g h X) (s : I → Bool) (hn : 0 < n)
    (hi : Fintype.card I ≤ n) :
    Cost g (padded I) (X,s) (pad s X) (14*(n*n)) (h+2) := by
  refine Cost.weaken (Cost.matrix (w:=10) fun i j => ?_) (area_bound hn hi hi) le_rfl
  have hs (i : I) : Cost g (.atIdx .snd i : Code (Both (Mat I I) (Tags I)) Flag)
      (X,s) (s i) 2 0 := ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩
  rw [pad_at]
  refine Cost.weaken (Cost.cond (w':=7) (h':=h+2) (hs i) ?_) le_rfl (by omega)
  by_cases he : s i = true
  · simp only [he,ite_true,Bool.true_and]
    refine Cost.weaken (Cost.cond (w':=4) (h':=h+2) (hs j) ?_) le_rfl (by omega)
    split
    · exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,(hx i j).trans (by omega)⟩
    · exact (Cost.lit _ _ false).weaken (by decide) (by omega)
  · have hf := Bool.eq_false_iff.mpr he
    simp only [hf,Bool.false_and,Bool.false_eq_true,ite_false]
    simpa using (Cost.lit (A:=Both (Mat I I) (Tags I)) g (X,s) (decide (i=j))).weaken
      (show 1 ≤ 7 by decide) (show 2 ≤ h+2 by omega)

end Rank2.Parity

