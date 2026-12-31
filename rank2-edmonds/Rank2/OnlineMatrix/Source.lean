import Rank2.OnlineMatrix.Pack
import Rank2.UniformElim.Execute

/-! Reference arithmetic programs over arbitrary finite labels. The
time spent emitting the ordinal program is reserved explicitly. Only
the simulation proof uses the reference, never the online evaluator. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Online.Ordinal
open UniformMM Run
variable {A B : Wire} {I J T U V K : Type} [Field K] [DecidableEq K]
variable [Fintype I] [Fintype J] [Fintype T] [Fintype U] [Fintype V]

def reserve (w : ℕ) (p : Code A B) : Code A B :=
  (.keep (.tab fun _ : Fin w => .flag false) .fst : Code A A).seq p

theorem run_reserve (w : ℕ) (p : Code A B) (h : K → ℕ) (x : A K) :
    (reserve w p).run h x =
      ⟨(p.run h x).val,3*w+(p.run h x).work,(p.run h x).peak⟩ := by
  simp [reserve,Code.run,Run.bind,Run.tab,Run.step,Run.pure,Nat.mul_comm]

theorem run_rows (h : K → ℕ) (u : U → I) (v : V → J) (x : Matrix I J K) :
    (Code.getRows u v).run h x = ⟨x.submatrix u v,
      Code.matCost (Fintype.card U) (Fintype.card V) 4,0⟩ := by
  simp [Code.getRows,Code.matrix,Code.get,Code.atIdx,Code.run,Run.pure,Run.step,
    Run.bind,Run.tab,Code.matCost,Matrix.submatrix]
  congr 1
  exact Nat.eq_zero_of_le_zero (Finset.sup_le (fun _ _ => Finset.sup_le (fun _ _ => le_rfl)))

theorem run_rows_wire (h : K → ℕ) (u : U → I) (v : V → J) (x : Mat I J K) :
    (Code.getRows u v).run h x = ⟨(Matrix.of x).submatrix u v,
      Code.matCost (Fintype.card U) (Fintype.card V) 4,0⟩ :=
  run_rows h u v (Matrix.of x)

def area (a b c : ℕ) := rect a c+rect c b+rect a b+(b+1)
def two (a b : ℕ) := rect a b+rect b a

def charge (p a : ℕ) := 3*(p+a)+6*a

theorem rows_le (a b : ℕ) : Code.matCost a b 4 ≤ 6*rect a b := by
  rw [Code.matCost,rect]
  nlinarith

variable [Address I] [Address J] [Address T]
  (u : Names I) (v : Names J) (z : Names T)

def matmul (p : UniformMM.Product u.n v.n z.n) : MM.Product I J T :=
  reserve (p.work + area u.n v.n z.n)
    (((Code.pair (Code.fst.seq (Code.getRows u.eqv z.eqv))
      (Code.snd.seq (Code.getRows z.eqv v.eqv))).seq p.code).seq
        (Code.getRows u.eqv.symm v.eqv.symm))

def solve (p : UniformElim.Solve u.n v.n) : Elim.Solve I J :=
  reserve (p.work + two u.n v.n)
    (((Code.getRows u.eqv v.eqv).seq p.code).seq
      (.pair .fst (.seq .snd (Code.getRows v.eqv.symm u.eqv.symm))))

def spent (a b c : ℕ) :=
  Code.matCost a c 4 + Code.matCost c b 4 + Code.matCost a b 4

def spent₂ (a b : ℕ) := Code.matCost a b 4 + Code.matCost b a 4

theorem spent_le (a b c : ℕ) : spent a b c ≤ 6*area a b c := by
  have h := rows_le a c
  have g := rows_le c b
  have k := rows_le a b
  unfold spent area
  omega

theorem spent₂_le (a b : ℕ) : spent₂ a b ≤ 6*two a b := by
  have h := rows_le a b
  have g := rows_le b a
  unfold spent₂ two
  omega

theorem run_matmul (p : UniformMM.Product u.n v.n z.n) (h : K → ℕ)
    (x : Matrix I T K) (y : Matrix T J K) :
    (matmul u v z p).run h (x,y) =
      let r := p.code.run h (x.submatrix u.eqv z.eqv,y.submatrix z.eqv v.eqv)
      ⟨(Matrix.of r.val).submatrix u.eqv.symm v.eqv.symm,
        3*(p.work+area u.n v.n z.n) + spent u.n v.n z.n + r.work,r.peak⟩ := by
  unfold matmul
  rw [run_reserve]
  simp only [Code.run,Run.bind,Run.pure,run_rows,run_rows_wire,Fintype.card_fin,← u.count,← v.count,
    Nat.zero_add,Nat.add_zero,Nat.zero_max,Nat.max_zero,spent]
  congr 1
  omega

theorem run_solve (p : UniformElim.Solve u.n v.n) (h : K → ℕ) (x : Matrix I J K) :
    (solve u v p).run h x =
      let r := p.code.run h (x.submatrix u.eqv v.eqv)
      ⟨(r.val.1,(Matrix.of r.val.2).submatrix v.eqv.symm u.eqv.symm),
        3*(p.work+two u.n v.n)+spent₂ u.n v.n+r.work,r.peak⟩ := by
  unfold solve
  erw [run_reserve]
  simp only [Code.run,Run.bind,Run.pure,run_rows,run_rows_wire,Fintype.card_fin,← u.count,← v.count,
    Nat.zero_add,Nat.add_zero,Nat.zero_max,Nat.max_zero,spent₂]
  congr 1
  omega

end Rank2.Online.Ordinal

