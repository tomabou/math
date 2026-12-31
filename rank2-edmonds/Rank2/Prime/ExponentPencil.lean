import Rank2.Prime.ExponentBorder
import Rank2.Forest.PrimalContract

/-! The masked reciprocal as an ordinary instance of the factored rank-two problem.
The coordinate maps are fixed by dimensions before the field or any masks are read. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}
  {I : Fin r ↪ Fin n} {J : Fin r ↪ Fin p} {y : Primal.Report n p m}

abbrev side (n m : ℕ) := m * 2 + n

def number (n m : ℕ) : Axis n m ≃ Fin (side n m) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def select (m : ℕ) (I : Fin r ↪ Fin n) : Axis r m ↪ Fin (side n m) :=
  ((Function.Embedding.refl (Line m)).sumMap I).trans (number n m).toEmbedding

@[simp] theorem select_left (I : Fin r ↪ Fin n) (q : Line m) :
    select m I (.inl q) = number n m (.inl q) := rfl

@[simp] theorem select_right (I : Fin r ↪ Fin n) (i : Fin r) :
    select m I (.inr i) = number n m (.inr (I i)) := rfl

def constant (a : Data n p m K) (y : Primal.Report n p m) : Axis n m → Axis p m → K
  | .inl _, .inl _ => 0
  | .inl q, .inr j => if y.2.2.2 j then -a.2.2 q.1 q.2 j else 0
  | .inr i, .inl q => if y.2.2.1 i then (if y.2.1 q.1 then a.2.1 q.1 i q.2 else 0) else 0
  | .inr i, .inr j => if y.2.2.1 i then (if y.2.2.2 j then a.1 i j else 0) else 0

def change (n : ℕ) (q : Line m) (i : Fin (side n m)) : K :=
  if i = number n m (.inl q) then 1 else 0

def input (a : Data n p m K) (y : Primal.Report n p m) : Data (side n m) (side p m) m K :=
  (fun i j => constant a y ((number n m).symm i) ((number p m).symm j),
   fun k i l => change n (k,l) i,fun k l j => change p (k,l) j)

theorem change_at (q : Line m) (x : Axis n m) :
    (change n q (number n m x) : K) = if x = .inl q then 1 else 0 := by
  simp [change]

theorem base_at (a : Data n p m K) (y : Primal.Report n p m) (x : Axis n m) (z : Axis p m) :
    (input a y).1 (number n m x) (number p m z) = constant a y x z := by
  simp [input]

theorem entry_at (a : Data n p m K) (y : Primal.Report n p m) (x : Axis n m)
    (z : Axis p m) (k : Fin m) :
    entry (input a y) k (number n m x) (number p m z) =
      ∑ l : Fin 2, if x = .inl (k,l) then (if z = .inl (k,l) then (1:K) else 0) else 0 := by
  simp only [entry,input,change_at,ite_mul,zero_mul,one_mul]

theorem moving_at (a : Data n p m K) (y : Primal.Report n p m) (t : Support m)
    (q u : Line m) :
    symbolic (input a y) t (number n m (.inl q)) (number p m (.inl u)) =
      if q = u then (if t q.1 then X q.1 else 0) else 0 := by
  rcases q with ⟨i,v⟩
  rcases u with ⟨j,w⟩
  simp only [symbolic,Matrix.of_apply,base_at,constant,map_zero,zero_add,entry_at,
    Sum.inl.injEq,Prod.mk.injEq]
  rw [Finset.sum_eq_single_of_mem i (mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem v (mem_univ _)]
    · by_cases hi : i = j <;> by_cases hv : v = w <;>
        simp [hi,hv, @eq_comm _ j i,@eq_comm _ w v]
    · intro l _ hl
      simp [Ne.symm hl]
  · intro k _ hk
    simp [Ne.symm hk]

theorem right_at (a : Data n p m K) (y : Primal.Report n p m) (t : Support m)
    (x : Axis n m) (j : Fin p) :
    symbolic (input a y) t (number n m x) (number p m (.inr j)) = C (constant a y x (.inr j)) := by
  simp [symbolic,base_at,entry_at]

theorem left_at (a : Data n p m K) (y : Primal.Report n p m) (t : Support m)
    (i : Fin n) (z : Axis p m) :
    symbolic (input a y) t (number n m (.inr i)) (number p m z) = C (constant a y (.inr i) z) := by
  simp [symbolic,base_at,entry_at]

end Rank2.Exponent

