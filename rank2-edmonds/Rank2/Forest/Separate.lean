import Rank2.Forest.ActivationCode

/-! Building the distinguished input vector in a prescribed column set.
At the first pass these are all columns. An interval instead uses just
the columns which carry independent information for newly active rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Fast Code Run Polynomial

variable {m n d : ℕ} {K J : Type} [Field K]

def vector (v : Fin n → K) : Matrix (Fin n) Unit K := Matrix.of fun i _ => v i

def rowData (R : Matrix (Line m) (Fin n) K) (i : Fin (m*2)) (j : Fin n) :=
  R (finProdFinEquiv.symm i) j

def Hits [Fintype J] (R : Matrix (Line m) J K) (v : Matrix J Unit K) :=
  ∀ i, (∃ j, R i j ≠ 0) → (R*v) i () ≠ 0

def BlockLive (R : Matrix (Line m) J K) (i : Fin m) :=
  ∃ j c, R (i,j) c ≠ 0

def Distinct [Fintype J] (R : Matrix (Line m) J K) (v : Matrix J Unit K) :=
  ∀ i, BlockLive R i → col (R*v) i ≠ 0

variable {R : Matrix (Line m) J K} {b : Right m K} {i : Fin m}

theorem block_input [Fintype J] (v : Matrix J Unit K) (h : col (R*v) i ≠ 0) :
    BlockLive R i := by
  by_contra he
  apply h
  ext j ⟨⟩
  rw [col_apply,Matrix.mul_apply,Matrix.zero_apply]
  exact Finset.sum_eq_zero fun c _ => by
    have hz : R (i,j) c = 0 := by
      by_contra hn
      exact he ⟨j,c,hn⟩
    rw [hz,zero_mul]

theorem Hits.distinct [Fintype J] {v : Matrix J Unit K} (h : Hits R v) : Distinct R v := by
  rintro i ⟨j,c,hc⟩ hz
  exact h (i,j) ⟨c,hc⟩ (congrArg (fun z : Vec K => z j ()) hz)

theorem Distinct.iff [Fintype J] {v : Matrix J Unit K} (h : Distinct R v) (i : Fin m) :
    BlockLive R i ↔ col (R*v) i ≠ 0 := ⟨h i,block_input v⟩

theorem separator {R : Matrix (Line m) (Fin n) K} {v : Fin n → K}
    (h : ∀ i, (∃ j, rowData R i j ≠ 0) → ∑ j, rowData R i j * v j ≠ 0) :
    Hits R (vector v) := by
  intro i hi
  rw [Matrix.mul_apply]
  simpa only [rowData,Equiv.symm_apply_apply,vector,Matrix.of_apply] using
    h (finProdFinEquiv i) (by simpa only [rowData,Equiv.symm_apply_apply])

variable [Fintype J] {p : Fin m → Fin m} {C : Mid m K}

theorem Activation.Sweep.distinct {v : Matrix J Unit K} {F : Matrix J (Fin n) K}
    {w : Matrix (Fin n) Unit K} {x : K}
    (hs : Activation.Sweep p C (R*v) ((R*F)*w) x)
    (hw : Hits (R*F) w)
    (hf : ∀ i, BlockLive R i → col (R*v) i = 0 → BlockLive (R*F) i) :
    Distinct R (v + x • (F*w)) := by
  intro i hi
  rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc R F]
  exact hs.nonzero (or_iff_not_imp_left.mpr fun h => hw.distinct _ (hf i hi (not_not.mp h)))

section Program
variable {w u W U h r : ℕ} [DecidableEq K] {g : Gauge K} {A : Wire}
    {x : A K} {Z : Code A (Point d)} {z : Fin d → K}
    {R : Matrix (Line m) (Fin n) K}

def packRows (M : Code A (Mat (Line m) (Fin n))) :
    Code A (Table (Fin (m*2)) (Point n)) :=
  .tab fun i => M.atIdx (finProdFinEquiv.symm i)

def separate (Z : Code A (Point d)) (M : Code A (Mat (Line m) (Fin n)))
    (q : Separate d (m*2) n) := Code.seq (.pair Z (packRows M)) q

theorem separate_meets {q : Separate d (m*2) n} {P : ℕ[X]}
    {M : Code A (Mat (Line m) (Fin n))}
    (hq : Separates q r P) (hz : Stage.Alphabet g h z)
    (hZ : Meets (Z.run (height g) x) z W U) (hm : Reads g M x R w u)
    (hr : ∀ i j, height g (R i j) ≤ u) :
    ∃ y : Fin n → K, Meets ((separate Z M q).run (height g) x) y
      (W+m*2*(w+4)+r) (max (max U u) (P.eval (h+m*2+n+u))) ∧
      Stage.Bounded g h y ∧ Hits R (vector y) := by
  have he := Code.tab_meets fun i : Fin (m*2) =>
    atIdx_meets (finProdFinEquiv.symm i) (show Meets _ (fun i j => R i j) w u from hm)
  rw [Fintype.card_fin] at he
  obtain ⟨y,hy,hh,hs⟩ := hq K g h u z (rowData R) hz (fun i j => hr (finProdFinEquiv.symm i) j)
  refine ⟨y,seq_meets (pair_meets hZ he) hy,?_,separator hs⟩
  intro i
  obtain ⟨j,hj⟩ := hh i
  rw [← hj]
  exact hz.2 j

end Program
end Rank2.Forest
