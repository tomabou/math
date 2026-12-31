import Rank2.UniformMM.Table
import Rank2.UniformMM.Digits
import Rank2.UniformMM.Linear
import Rank2.Expand

/-! Elementary block transformations using row-major addresses. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM MM.Formula Emission

variable {i j k r h w q L b : ℕ} {W : Shape}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def tiles (M : Matrix (Fin (i*h)) (Fin (k*q)) K) :
    Matrix (Fin i × Fin h) (Fin k × Fin q) K :=
  M.submatrix finProdFinEquiv finProdFinEquiv

def flat (M : Matrix (Fin i × Fin h) (Fin j × Fin w) K) :
    Matrix (Fin (i*h)) (Fin (j*w)) K :=
  M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm

omit [DecidableEq K] in
theorem flat_mul (A : Matrix (Fin (i*h)) (Fin (k*q)) K)
    (B : Matrix (Fin (k*q)) (Fin (j*w)) K) : flat (tiles A * tiles B) = A*B := by
  unfold tiles
  rw [Matrix.submatrix_mul_equiv]
  ext u v
  simp only [flat, Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem gridCost (a b c : ℕ) : Code.matCost a b c =
    Code.matCost (Fintype.card (Fin a)) (Fintype.card (Fin b)) c := by simp

def blendTerm (T : Tensor r i k) (l : Fin r)
    (p : Emit W (Grid (i*h) (k*q))) (a : Fin h) (b : Fin q) (x : Fin (i*k)) :
    Emit W .num :=
  let z := unpack k i x
  let u := pack z.val.1 a
  let v := pack z.val.2 b
  (times (read T l z.val) (p.get u.val v.val)).charge (z.work + u.work + v.work + 3)

def blend (T : Tensor r i k) (l : Fin r) (p : Emit W (Grid (i*h) (k*q))) :
    Emit W (Grid h q) :=
  matrix fun a b => sum (blendTerm T l p a b)

theorem blend_meets {d} {T : Tensor r i k} {l : Fin r}
    {p : Emit W (Grid (i*h) (k*q))} {M : Matrix (Fin (i*h)) (Fin (k*q)) K} {x : W.w K}
    (ht : ∀ u, (read T l u).natAbs ≤ L)
    (hp : Reads g p.code x M 0 (b+2)) (hm : Panel g d b M) :
    Reads g (blend T l p).code x (mix (read T l) (tiles M))
      (mixWork L h q (i*k)) (b+mixHeight L (i*k)+2) ∧
    Panel g d (b+mixHeight L (i*k)) (mix (read T l) (tiles M)) := by
  simp only [blend, code_matrix, mixWork]
  rw [gridCost]
  apply Code.matrix_computes hm.pos (hm.mono (Nat.le_add_right ..)).bound
  intro a v
  change Computes _ _ _ (∑ z, (read T l z : K) * M (finProdFinEquiv (z.1,a))
    (finProdFinEquiv (z.2,v))) _ _ _
  rw [← Equiv.sum_comp finProdFinEquiv.symm]
  unfold mixHeight Code.linCost
  rw [← Nat.add_assoc b, ← Nat.add_assoc b]
  have hz := Computes.zero g x hm.pos hm.bound
  apply sum_computes (hz.weaken le_rfl (by omega))
  intro z
  simp only [blendTerm, code_charge, times_code, code_get, pack_val, unpack_val]
  exact Code.times_computes _ (Code.get_computes _ _ hp hm) (ht _)

def place (T : Tensor r i j) (h w : ℕ) (u : Fin (i*h)) (v : Fin (j*w)) :
    Emit (.arr r (Grid h w)) .num :=
  let a := unpack h i u
  let b := unpack w j v
  (sum fun l => (times (read T l (a.val.1,b.val.1))
    ((arg.fetch l).get a.val.2 b.val.2)).charge 3).charge (a.work + b.work)

def assemble (T : Tensor r i j) (h w : ℕ) :
    Emit (.arr r (Grid h w)) (Grid (i*h) (j*w)) :=
  matrix (place T h w)

theorem assemble_meets {d} {T : Tensor r i j} {F : Formula i j k r}
    {P : Fin r → Matrix (Fin h) (Fin w) K} (hr : 0 < r)
    (ht : read T = F.c) (hc : ∀ l z, (F.c l z).natAbs ≤ L)
    (hp : ∀ l, Panel g d b (P l)) :
    Reads g (assemble T h w).code (fun l a b => P l a b) (flat (F.join P))
      (joinWork L (i*h) (j*w) r) (b+mixHeight L r+2) ∧
    Panel g d (b+mixHeight L r) (flat (F.join P)) := by
  have hm := hp ⟨0,hr⟩
  unfold assemble joinWork
  rw [code_matrix]
  rw [gridCost]
  apply Code.matrix_computes hm.pos (hm.mono (Nat.le_add_right ..)).bound
  intro u v
  let A := fun l a b => P l a b
  have hz := Computes.zero g (A := (.arr r (Grid h w) : Shape).w) A hm.pos hm.bound
  simp only [place, code_charge, flat, Matrix.submatrix_apply, Formula.join,
    Matrix.of_apply, Code.linCost, mixHeight]
  rw [← Nat.add_assoc b, ← Nat.add_assoc b]
  apply sum_computes (hz.weaken le_rfl (by omega))
  intro z
  have hs : Reads g (Code.atIdx (Code.arg : Code (Table (Fin r) (Mat (Fin h) (Fin w))) _) z)
      A (P z) 2 (b+2) := ⟨rfl,le_rfl,Nat.zero_le _⟩
  simp only [code_charge, times_code, code_get, code_fetch, code_arg, unpack_val, ht]
  exact Code.times_computes _ (Code.get_computes _ _ hs (hp z)) (hc _ _)

end Rank2.UniformMM
