import Rank2.Large.Reduce
import Rank2.MatrixCode
import Rank2.GridCode

/-! A delayed sum of rank-one updates. The two factors are stored as
tables of row handles. The final scalar denominator of a probe is not
used as an input bound to the next update. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Cache

open Matrix Run Code
variable {I J K : Type} [Field K] [Fintype I] [Fintype J] {s k b N : ℕ} {g : Gauge K}

abbrev Tape (I J : Type) (s : ℕ) :=
  Both (Mat I J) (Both (Mat (Fin s) I) (Mat (Fin s) J))

structure Data (I J K : Type) (s : ℕ) where
  base : Matrix I J K
  left : Matrix (Fin s) I K
  right : Matrix (Fin s) J K

namespace Data
variable (T : Data I J K s)

def tape : Tape I J s K := (T.base,T.left,T.right)

def total := T.base + T.leftᵀ * T.right

def fresh (X : Matrix I J K) (s : ℕ) : Data I J K s := ⟨X,0,0⟩

def put (i : Fin s) (u : I → K) (v : J → K) : Data I J K s :=
  ⟨T.base,Matrix.of (Function.update (fun a => T.left a) i u), Matrix.of (Function.update (fun a => T.right a) i v)⟩

omit [Fintype I] [Fintype J] in
@[simp] theorem total_fresh (X : Matrix I J K) (s : ℕ) :
    (fresh X s).total = X := by simp [fresh,total]

structure Good (g : Gauge K) (b k : ℕ) : Prop where
  base : Small g b T.base
  left : Small g b T.left
  right : Small g b T.right
  clear : ∀ i : Fin s, k ≤ i.val → T.left i = 0

variable {T}

omit [Fintype I] [Fintype J] in
theorem good_fresh {X : Matrix I J K} (hx : Small g b X) (hb : 2 ≤ b) (s k : ℕ) :
    (fresh X s).Good g b k :=
  ⟨hx,fun _ _ => (height_zero g).trans hb,fun _ _ => (height_zero g).trans hb,fun _ _ => rfl⟩

omit [Fintype I] [Fintype J] in
theorem Good.put (ht : T.Good g b k) {u : I → K} {v : J → K} (hk : k < s)
    (hu : ∀ i, height g (u i) ≤ b) (hv : ∀ j, height g (v j) ≤ b) :
    (T.put ⟨k,hk⟩ u v).Good g b (k+1) := by
  refine ⟨ht.base,?_,?_,?_⟩
  · intro a i
    simp only [Data.put, Matrix.of_apply,Function.update_apply]
    split
    · exact hu i
    · exact ht.left a i
  · intro a j
    simp only [Data.put, Matrix.of_apply,Function.update_apply]
    split
    · exact hv j
    · exact ht.right a j
  · intro a ha
    have hn : a ≠ ⟨k,hk⟩ := by intro he; rw [he] at ha; simp at ha
    change Function.update (fun a => T.left a) ⟨k,hk⟩ u a = 0
    rw [Function.update_of_ne hn]
    exact ht.clear a (by omega)

omit [Fintype I] [Fintype J] in
theorem Good.total_put (ht : T.Good g b k) (u : I → K) (v : J → K) (hk : k < s) :
    (T.put ⟨k,hk⟩ u v).total = T.total + vecMulVec u v := by
  ext i j
  simp only [total, Data.put, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply,Matrix.vecMulVec_apply, add_assoc]
  congr 1
  let a : Fin s := ⟨k,hk⟩
  have hz : T.left a i = 0 := by rw [ht.clear a le_rfl]; rfl
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (fun l => T.left l i * T.right l j) (Finset.mem_univ a)]
  simp only [Function.update_apply]
  simp [a] at hz
  simp only [a,↓reduceIte,hz,zero_mul,add_zero]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hn := (Finset.mem_erase.mp hl).1
  simp [hn]

end Data

def base : Code (Tape I J s) (Mat I J) := .fst
def left : Code (Tape I J s) (Mat (Fin s) I) := .seq .snd .fst
def right : Code (Tape I J s) (Mat (Fin s) J) := .seq .snd .snd

def entry (s : ℕ) (i : I) (j : J) : Code (Tape I J s) Scalar :=
  .add (get base i j) (fixedSum fun a => .mul (get left a i) (get right a j))

def readCost (s : ℕ) := 10*s+6
def readH (N b : ℕ) := b + multH N b b + 3

variable [DecidableEq K] {T : Data I J K s}

omit [Fintype I] [Fintype J] in
theorem base_meets (g : Gauge K) (T : Data I J K s) :
    Reads g base T.tape T.base 0 0 := ⟨rfl,le_rfl,le_rfl⟩

omit [Fintype I] [Fintype J] in
theorem left_meets (g : Gauge K) (T : Data I J K s) :
    Reads g left T.tape T.left 0 0 := ⟨rfl,le_rfl,le_rfl⟩

omit [Fintype I] [Fintype J] in
theorem right_meets (g : Gauge K) (T : Data I J K s) :
    Reads g right T.tape T.right 0 0 := ⟨rfl,le_rfl,le_rfl⟩

theorem entry_meets (ht : T.Good g b k) (hi : Fintype.card I ≤ N)
    (hj : Fintype.card J ≤ N) (hs : s ≤ N) (i : I) (j : J) :
    Meets ((entry s i j).run (height g) T.tape) (T.total i j) (readCost s) (readH N b) := by
  have hs' : Fintype.card (Fin s) ≤ N := by simpa
  obtain ⟨d,hd⟩ := ht.left.panel hs' hi
  obtain ⟨e,he⟩ := ht.right.panel hs' hj
  have hx := hd.pos
  have hy := he.pos
  have hp : ValidScale g (vol N b + vol N b) (d*e) := hd.bound.mul he.bound
  have hu := fixedSum_computes (x := T.tape) (u := fun a => T.left a i * T.right a j)
    (f := fun a => .mul (get left a i) (get right a j)) (mul_ne_zero hx hy) hp
    (fun a => (get_computes a i ((left_meets g T).weaken le_rfl (Nat.zero_le _)) hd).mul
      (get_computes a j ((right_meets g T).weaken le_rfl (Nat.zero_le _)) he))
  have hq := hu.1
  rw [Fintype.card_fin] at hq
  have hv := (ht.left.transpose.mul ht.right hi hs' hj) i j
  have hh := height_add (ht.base i j) hv
  rw [Matrix.mul_apply] at hh
  refine (op_meets .add (get_meets i j (base_meets g T)) hq (Nat.zero_le _)
    (by unfold multH; omega) hh).weaken ?_ le_rfl
  unfold readCost
  change 4+(10*s+1+1) ≤ _
  omega

end Rank2.Large.Cache
