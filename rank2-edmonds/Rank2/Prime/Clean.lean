import Rank2.Prime.Taylor

/-! One input feedback makes each diagonal cell scalar. All defects, interactions and restriction tests are preserved. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def feedback (W : Cells m K) (j : Fin m) := Cut.line (-delta W j) (W j j 0 1)

def clean (W : Cells m K) : Cells m K := fun i j => W i j - Cut.src * feedback W j

@[simp] theorem clean_P (W : Cells m K) (i j : Fin m) :
    clean W i j 0 0 = W i j 0 0 + delta W j := by
  simp [clean,Cut.src,feedback,Cut.line,Matrix.mul_apply]

@[simp] theorem clean_Q (W : Cells m K) (i j : Fin m) :
    clean W i j 0 1 = W i j 0 1 - W j j 0 1 := by
  simp [clean,Cut.src,feedback,Cut.line,Matrix.mul_apply]

@[simp] theorem clean_H (W : Cells m K) (i j : Fin m) :
    clean W i j 1 0 = W i j 1 0 := by
  simp [clean,Cut.src,feedback,Cut.line,Matrix.mul_apply]

@[simp] theorem clean_K (W : Cells m K) (i j : Fin m) :
    clean W i j 1 1 = W i j 1 1 := by
  simp [clean,Cut.src,feedback,Cut.line,Matrix.mul_apply]

@[simp] theorem clean_delta (W : Cells m K) (i : Fin m) : delta (clean W) i = 0 := by
  simp [delta]

@[simp] theorem clean_defect (W : Cells m K) (i j : Fin m) :
    defect (clean W) i j = defect W i j := by
  simp [defect]

@[simp] theorem clean_skew (W : Cells m K) (i j : Fin m) :
    skewDefect (clean W) i j = skewDefect W i j := by
  simp [skewDefect]

theorem adjust (hf : Framed a b (Support.all m) F G)
    (C : Mid m K) :
    ∃ C' : Mid m K, cells F C' G = clean (cells F C G) ∧
      ∀ s t, Vanishes a C' b s t ↔ Vanishes a C b s t := by
  let f := feedback (cells F C G)
  let g := fun _ : Fin m => (0 : Cut.Col K)
  refine ⟨Cut.closed a C b (Cut.loadRow G f) (Cut.loadCol F g),?_,fun _ _ => Cut.feedback _ _⟩
  funext i j
  rw [Cut.cells_closed hf]
  simp only [g,Matrix.zero_mul,sub_zero]
  rfl

structure Standard (W : Cells m K) : Prop where
  pivot : ∀ i, W i i 0 0 = W i i 1 1
  clean : ∀ i, W i i 0 1 = 0
  loop : ∀ i, W i i 1 0 = 0
  skew : ∀ i j, W j i 1 0 = -W i j 1 0
  rev : ∀ i j, W i j 1 0 ≠ 0 → W i j 1 1 = W j i 0 0
  opp : ∀ i j, W i j 1 0 ≠ 0 → W j i 0 1 = -W i j 0 1

theorem standard (hf : Framed a b (Support.all m) F G)
    (hl : Local a C b (Support.all m)) : Standard (clean (cells F C G)) := by
  refine ⟨?_,fun _ => by simp,?_,?_,?_,?_⟩
  · intro i
    simp [delta]
  · intro i
    rw [clean_H]
    exact hf.diag hl rfl
  · intro i j
    rw [clean_H,clean_H]
    exact hf.skew hl rfl rfl
  · intro i j he
    rw [clean_H,←hf.hit C rfl rfl] at he
    rw [clean_K,clean_P]
    exact sub_eq_zero.mp (hf.edge_equal hl rfl rfl he)
  · intro i j he
    rw [clean_H,←hf.hit C rfl rfl] at he
    rw [clean_Q,clean_Q]
    exact eq_neg_of_add_eq_zero_right (hf.edge_cancel hl rfl rfl he)

end Rank2.Prime
