import Rank2.Internal.ValueMasked

/-! Counted assembly of the numeric masked matrix for a second support.
The diagonal of the leading block is a pair of copies of its mask. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Pencil Exponent Run

variable {n p m b : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K}

abbrev Snapshot (n p m : ℕ) := Both (Source n p m) (Mask m)

def element : Axis n m → Axis p m → Code (Snapshot n p m) Scalar
  | .inl q, .inl u => if q = u then
      .cond (Code.atIdx .snd q.1) (.lit true) (.lit false) else .lit false
  | x, z => .seq .fst (read x z)

theorem element_ok (ha : InputBound g b a) (y : Primal.Report n p m) (t : Support m)
    (x : Axis n m) (z : Axis p m) :
    Meets ((element x z).run (height g) ((a,y),t))
      (sample a y t (number n m x) (number p m z)) 12 (b+5) ∧
      height g (sample a y t (number n m x) (number p m z)) ≤ b+5 := by
  have hx : Meets ((Code.fst : Code (Snapshot n p m) _).run (height g) ((a,y),t))
      (a,y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hc : Meets ((Code.fst.seq (read x z) : Code (Snapshot n p m) _).run
      (height g) ((a,y),t)) (constant a y x z) 12 (b+5) ∧
      height g (constant a y x z) ≤ b+5 := by
    have hr := read_ok ha y x z
    exact ⟨(Code.seq_meets hx hr.1).weaken le_rfl (by omega),hr.2⟩
  rcases x with q | i <;> rcases z with u | j
  · have hz := height_zero g
    have ho := height_one g
    rw [sample_move]
    by_cases h : q = u
    · subst u
      cases ht : t q.1 <;>
        simp [element,Code.atIdx,Code.run,Meets,Run.bind,Run.pure,Run.step,ht] <;> omega
    · simp [element,h,Code.run,Meets,Run.step]
      omega
  · rw [sample_fixed _ _ _ _ _ (by simp)]
    exact hc
  · rw [sample_fixed _ _ _ _ _ (by simp)]
    exact hc
  · rw [sample_fixed _ _ _ _ _ (by simp)]
    exact hc

def snapshot (n p m : ℕ) : Code (Snapshot n p m) (Mat (Dim n m) (Dim p m)) :=
  .tab fun i => .tab fun j => element ((number n m).symm i) ((number p m).symm j)

theorem at_index (ha : InputBound g b a) (y : Primal.Report n p m) (t : Support m)
    (i : Dim n m) (j : Dim p m) :
    Meets ((element ((number n m).symm i) ((number p m).symm j)).run
      (height g) ((a,y),t)) (sample a y t i j) 12 (b+5) ∧
      height g (sample a y t i j) ≤ b+5 := by
  simpa only [Equiv.apply_symm_apply] using
    element_ok ha y t ((number n m).symm i) ((number p m).symm j)

theorem snapshot_ok (ha : InputBound g b a) (y : Primal.Report n p m) (t : Support m) :
    Meets ((snapshot n p m).run (height g) ((a,y),t)) (sample a y t)
      (buildW n p m) (b+5) ∧ Small g (b+5) (sample a y t) := by
  have h := Code.tab_meets fun i => Code.tab_meets fun j => (at_index ha y t i j).1
  simp only [Dim,Fintype.card_fin] at h
  exact ⟨h.weaken (by unfold buildW; omega) le_rfl,fun i j => (at_index ha y t i j).2⟩

end Rank2.Value
