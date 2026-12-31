import Rank2.InverseHeight
import Rank2.Padding

/-! Composition rules for array programs used in block elimination. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Matrix Run

variable {I J U V K : Type} [Field K] {W : Wire} {g : Gauge K}
    {w w' t t' b c H B N n : ℕ} {x : W K}
    [Fintype I] [Fintype J] [Fintype U] [Fintype V]

namespace Code

def call {A B C : Wire} (op : Code (Both A B) C) (p : Code W A) (q : Code W B) : Code W C :=
  (pair p q).seq op

def getRows (f : U → I) (q : V → J) : Code (Mat I J) (Mat U V) :=
  matrix fun i j => get .arg (f i) (q j)

def tr : Code (Mat I J) (Mat J I) :=
  matrix fun i j => get .arg j i

def minusM : Code (Both (Mat I J) (Mat I J)) (Mat I J) :=
  matrix fun i j => sub (get .fst i j) (get .snd i j)

def catCols : Code (Both (Mat I J) (Mat I U)) (Mat I (J ⊕ U)) :=
  matrix fun i k => Sum.elim (get .fst i) (get .snd i) k

def catRows : Code (Both (Mat I J) (Mat U J)) (Mat (I ⊕ U) J) :=
  matrix fun k j => Sum.elim (fun i => get .fst i j) (fun i => get .snd i j) k

variable [DecidableEq K]

theorem call_meets {A B C : Wire} {op : Code (Both A B) C} {p : Code W A} {q : Code W B}
    {y : A K} {z : B K} {v : C K}
    (hp : Meets (p.run (height g) x) y w b) (hq : Meets (q.run (height g) x) z w' c)
    (hop : Meets (op.run (height g) (y,z)) v t H) :
    Meets ((call op p q).run (height g) x) v (w+w'+t) (max (max b c) H) :=
  seq_meets (pair_meets hp hq) hop

theorem area {i j : ℕ} (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) (hw : w ≤ 9) :
    matCost i j w ≤ 13*(n*n) := by
  have hi' := hi.trans (Nat.le_mul_of_pos_right n hn)
  unfold matCost
  rw [mul_add, ← mul_assoc]
  calc
    _ ≤ n*n*11 + n*n*2 := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hi hj) (by omega))
      (Nat.mul_le_mul_right _ hi')
    _ = _ := by ring

theorem getRows_meets (g : Gauge K) (A : Matrix I J K) (f : U → I) (q : V → J)
    (hn : 0 < n) (hu : Fintype.card U ≤ n) (hv : Fintype.card V ≤ n) :
    Reads g (getRows f q) A (A.submatrix f q) (13*(n*n)) 0 := by
  have hp : Reads g Code.arg A A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (matrix_meets (M := A.submatrix f q) (f := fun i j => get .arg (f i) (q j))
    (fun i j => get_meets (f i) (q j) hp)).weaken (area hn hu hv (by decide)) le_rfl

theorem tr_meets (g : Gauge K) (A : Matrix I J K)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    Reads g tr A Aᵀ (13*(n*n)) 0 := by
  have hp : Reads g Code.arg A A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (matrix_meets (M := Aᵀ) (f := fun i j => get .arg j i)
    (fun i j => get_meets j i hp)).weaken (area hn hj hi (by decide)) le_rfl

theorem minusM_meets {A D : Matrix I J K}
    (ha : Small g b A) (hd : Small g c D)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    Reads g minusM (A,D) (A-D) (13*(n*n)) (b+c+3) := by
  have hp : Reads g (.fst : Code (Both (Mat I J) (Mat I J)) _) (A,D) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hq : Reads g (.snd : Code (Both (Mat I J) (Mat I J)) _) (A,D) D 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  apply Reads.weaken (w := matCost (Fintype.card I) (Fintype.card J) 9)
    (H := b+c+3) _ (area hn hi hj le_rfl) le_rfl
  apply matrix_meets
  intro i j
  exact op_meets .sub (get_meets i j hp) (get_meets i j hq) (Nat.zero_le _)
    (Nat.zero_le _) (height_sub (ha i j) (hd i j))

theorem catCols_meets (g : Gauge K) (A : Matrix I J K) (D : Matrix I U K)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hj : Fintype.card (J ⊕ U) ≤ n) :
    Reads g catCols (A,D) (fromCols A D) (13*(n*n)) 0 := by
  have hp : Reads g (.fst : Code (Both (Mat I J) (Mat I U)) _) (A,D) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hq : Reads g (.snd : Code (Both (Mat I J) (Mat I U)) _) (A,D) D 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  apply Reads.weaken (w := matCost (Fintype.card I) (Fintype.card (J ⊕ U)) 4)
    (H := 0) _ (area hn hi hj (by decide)) le_rfl
  apply matrix_meets
  rintro i (j|j)
  · exact get_meets i j hp
  · exact get_meets i j hq

theorem catRows_meets (g : Gauge K) (A : Matrix I J K) (D : Matrix U J K)
    (hn : 0 < n) (hi : Fintype.card (I ⊕ U) ≤ n) (hj : Fintype.card J ≤ n) :
    Reads g catRows (A,D) (fromRows A D) (13*(n*n)) 0 := by
  have hp : Reads g (.fst : Code (Both (Mat I J) (Mat U J)) _) (A,D) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hq : Reads g (.snd : Code (Both (Mat I J) (Mat U J)) _) (A,D) D 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  apply Reads.weaken (w := matCost (Fintype.card (I ⊕ U)) (Fintype.card J) 4)
    (H := 0) _ (area hn hi hj (by decide)) le_rfl
  apply matrix_meets
  rintro (i|i) j
  · exact get_meets i j hp
  · exact get_meets i j hq
end Code


def prodH (N H b c : ℕ) := b+c+vol N b + vol N c + H + 2

variable [DecidableEq K] {A : Matrix I J K} {p : Code W (Mat I J)}

def Expr (g : Gauge K) (p : Code W (Mat I J)) (x : W K) (A : Matrix I J K) (w b : ℕ) :=
  Reads g p x A w b ∧ Small g b A

namespace Expr
omit [Fintype I] [Fintype J] in
theorem weaken (hp : Expr g p x A w b) (hw : w ≤ w') (hb : b ≤ c) :
    Expr g p x A w' c := ⟨hp.1.weaken hw hb, hp.2.mono hb⟩

theorem mul {D : Matrix J U K} {q : Code W (Mat J U)} {m : MM.Product I U J}
    (hp : Expr g p x A w b) (hq : Expr g q x D w' c)
    (hm : MM.Valid m t H)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hu : Fintype.card U ≤ N) :
    Expr g (Code.call m p q) x (A*D) (w+w'+t) (prodH N H b c) := by
  obtain ⟨d,hd⟩ := hp.2.panel hi hj
  obtain ⟨e,he⟩ := hq.2.panel hj hu
  obtain ⟨hr,ho⟩ := hm K g hd he
  refine ⟨?_, fun i j => (ho.height_le i j).trans (by unfold prodH; omega)⟩
  have hpa := hp.1
  have hqa := hq.1
  unfold Reads at hpa hqa hr ⊢
  exact (Code.call_meets hpa hqa hr).weaken le_rfl (by unfold prodH; omega)

theorem sub {D : Matrix I J K} {q : Code W (Mat I J)}
    (hp : Expr g p x A w b) (hq : Expr g q x D w' c)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    Expr g (Code.call .minusM p q) x (A-D) (w+w'+13*(n*n)) (b+c+3) := by
  have hr := Code.minusM_meets hp.2 hq.2 hn hi hj
  refine ⟨?_, hp.2.sub hq.2⟩
  have hpa := hp.1
  have hqa := hq.1
  unfold Reads at hpa hqa hr ⊢
  exact (Code.call_meets hpa hqa hr).weaken le_rfl (by omega)

theorem cols {D : Matrix I U K} {q : Code W (Mat I U)}
    (hp : Expr g p x A w b) (hq : Expr g q x D w' c)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hj : Fintype.card (J ⊕ U) ≤ n) :
    Expr g (Code.call .catCols p q) x (fromCols A D) (w+w'+13*(n*n)) (b+c) := by
  have hr := Code.catCols_meets g A D hn hi hj
  refine ⟨?_, (hp.2.mono (Nat.le_add_right b c)).cols (hq.2.mono (Nat.le_add_left c b))⟩
  have hpa := hp.1
  have hqa := hq.1
  unfold Reads at hpa hqa hr ⊢
  exact (Code.call_meets hpa hqa hr).weaken le_rfl (by omega)
end Expr

end Rank2
