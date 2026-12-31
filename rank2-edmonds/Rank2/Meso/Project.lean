import Rank2.Meso.Initialize

/-! A generic view of one stored table as an initial value plus a product. Materialization reads only the selected row and column maps. Neither map has to be injective. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J T U V : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype U] [Fintype V]
    {W : Wire} {z : W K} {r : U → I} {l : V → J}
    {i j v₀ t₀ w' N : ℕ}

structure View (W : Wire) (I J T : Type) where
  old : Code W (Mat I J)
  col : Code W (Mat I T)
  row : Code W (Mat T J)

namespace View

def States (o : View W I J T) (g : Gauge K) (z : W K) (h : ℕ) (Y : Matrix I J K) :=
  ∃ (B : Matrix I J K) (U : Matrix I T K) (V : Matrix T J K),
    Cost g o.old z B 0 h ∧ Cost g o.col z U 0 h ∧ Cost g o.row z V 0 h ∧ Y = B+U*V

def left (m n p a : ℕ) : View (Held m n p a) (Fin n) (Line m) (Line a) :=
  ⟨.seq .fst .fst, .seq .snd .fst, .seq (.seq (.seq .snd .snd) .snd) .fst⟩

def core (m n p a : ℕ) : View (Held m n p a) (Line m) (Line m) (Line a) :=
  ⟨.seq (.seq .fst .snd) .fst, .seq (.seq .snd .snd) .fst,
    .seq (.seq (.seq .snd .snd) .snd) .fst⟩

def right (m n p a : ℕ) : View (Held m n p a) (Line m) (Fin p) (Line a) :=
  ⟨.seq (.seq .fst .snd) .snd, .seq (.seq .snd .snd) .fst,
    .seq (.seq (.seq .snd .snd) .snd) .snd⟩

theorem left_ok (ha : Base g h A L C R) : (left m n p a).States g A h L :=
  ⟨_,_,_,(Cost.fst ha.dense.low A.2).left, (Cost.snd A.1 ha.factors).left,
    (Cost.snd A.1 ha.factors).right.right.left,ha.left⟩

theorem core_ok (ha : Base g h A L C R) : (core m n p a).States g A h C :=
  ⟨_,_,_,(Cost.fst ha.dense.low A.2).right.left, (Cost.snd A.1 ha.factors).right.left,
    (Cost.snd A.1 ha.factors).right.right.left,ha.core⟩

theorem right_ok (ha : Base g h A L C R) : (right m n p a).States g A h R :=
  ⟨_,_,_,(Cost.fst ha.dense.low A.2).right.right, (Cost.snd A.1 ha.factors).right.left,
    (Cost.snd A.1 ha.factors).right.right.right,ha.right⟩

def cut (p : Code W (Mat I J)) (r : U → I) (l : V → J) : Code W (Mat U V) :=
  matrix fun i j => Code.get p (r i) (l j)

theorem cut_ok {Y : Matrix I J K} {p : Code W (Mat I J)} (hp : Cost g p z Y 0 h)
    (r : U → I) (l : V → J) :
    Cost g (cut p r l) z (Y.submatrix r l) (matCost (Fintype.card U) (Fintype.card V) 4) h :=
  Cost.matrix fun i j => hp.cell (r i) (l j)

def showAt (o : View W I J T) (q : MM.Product U V T) (r : U → I) (l : V → J) :
    Code W (Mat U V) :=
  Code.call Cost.plusM (cut o.old r l) (Code.call q (cut o.col r id) (cut o.row id l))

end View

end Delay
end Rank2.Meso
