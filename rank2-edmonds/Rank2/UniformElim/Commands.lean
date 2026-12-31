import Rank2.UniformElim.Ordinal

/-! Correctness and costs of block loads, concatenation and transposition. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Matrix

variable {h w n N t u b c H : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {A B C X : Shape}

@[simp] theorem code_call (f : Emit (.pair A B) C) (p : Emit X A) (q : Emit X B) :
    (call f p q).code = Code.call f.code p.code q.code := rfl

@[simp] theorem code_tr : (tr : Emit (Grid h w) _).code = Code.tr := by
  simp only [tr, code_matrix, code_get, code_arg, Code.tr]

@[simp] theorem code_diff :
    (diff : Emit (.pair (Grid h w) (Grid h w)) _).code = Code.minusM := by
  simp only [diff, code_matrix, code_op, code_get, code_fst, code_snd, Code.minusM, Code.sub]

@[simp] theorem code_top : (top : Emit (Grid (h+h) w) _).code =
    Code.getRows (Fin.castAdd h : Fin h → Fin (h+h)) id := by
  simp only [top, code_matrix, code_get, code_arg, Code.getRows, id_eq]

@[simp] theorem code_bottom : (bottom : Emit (Grid (h+h) w) _).code =
    Code.getRows (Fin.natAdd h : Fin h → Fin (h+h)) id := by
  simp only [bottom, code_matrix, code_get, code_charge, code_arg, Code.getRows, id_eq]

theorem cat_ok (M P : Matrix (Fin w) (Fin h) K) (hn : 0 < n)
    (hw : w ≤ n) (hh : h+h ≤ n) :
    Reads g cat.code (M,P) (append (Matrix.fromCols M P)) (13*(n*n)) 0 := by
  have hp : Reads g (.fst : Code (Both (Mat (Fin w) (Fin h)) (Mat (Fin w) (Fin h))) _)
      (M,P) M 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hq : Reads g (.snd : Code (Both (Mat (Fin w) (Fin h)) (Mat (Fin w) (Fin h))) _)
      (M,P) P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  rw [cat, code_matrix]
  apply Reads.weaken (w := Code.matCost w (h+h) 4) (H := 0) _
    (Code.area hn hw hh (by decide)) le_rfl
  rw [gridCost]
  apply Code.matrix_meets
  intro i j
  cases j using Fin.addCases with
  | left j =>
    simp only [catAt, Fin.val_castAdd, j.isLt, ↓reduceDIte, append, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, id_eq]
    exact Code.get_meets i j hp
  | right j =>
    have hj : ¬h+j.val < h := by omega
    simp only [catAt, Fin.val_natAdd, hj, ↓reduceDIte, append, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, id_eq, Nat.add_sub_cancel_left]
    exact Code.get_meets i j hq

theorem cat_expr {W : Wire} {p q : Code W (Mat (Fin w) (Fin h))} {x : W K}
    {M P : Matrix (Fin w) (Fin h) K} (hp : Expr g p x M t b) (hq : Expr g q x P u c)
    (hn : 0 < n) (hw : w ≤ n) (hh : h+h ≤ n) :
    Expr g (Code.call cat.code p q) x (append (Matrix.fromCols M P))
      (t+u+13*(n*n)) (b+c) := by
  have hr := cat_ok (g := g) M P hn hw hh
  refine ⟨?_,((hp.2.mono (Nat.le_add_right b c)).cols
    (hq.2.mono (Nat.le_add_left c b))).submatrix _ _⟩
  have hpa := hp.1
  have hqa := hq.1
  unfold Reads at hpa hqa hr ⊢
  exact (Code.call_meets hpa hqa hr).weaken le_rfl (by omega)

theorem flip_correct {p : Solve h w} (hp : Elim.Correct p.code t N b H)
    (hn : 0 < n) (hh : h ≤ n) (hw : w ≤ n) :
    Elim.Correct (flip p).code (t + 26*(n*n)) N b H := by
  simp only [flip, code_seq, code_pair, code_fst, code_snd, code_tr]
  exact Elim.flip_correct hp hn (by simpa using hh) (by simpa using hw)

end Rank2.UniformElim
