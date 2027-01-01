import FastLDMI.Material
import FastLDMI.Frontier.Opened

/-!
# Realizing physical and auxiliary coordinates by contiguous indices
-/

namespace FastLDMI.Material.Pending

open Matrix Finset Sum LDMI Polar Polar.Frontier MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H : ℕ}
  {A : Sq K (m+n)} {G : Grid (Fin m) (Fin n) K}
  {i j b : Fin m} {u w : Fin n} {L B : Sq K m} {D J : Flags m}
  {f : Fin p → Fin m} {g : Fin k → Fin m}
  {F : Packet (Fin m) K} {a : Fin m → ℤ}

def decode (A : Sq K (m+n)) : Grid (Fin m) (Fin n) K :=
  A.submatrix finSumFinEquiv finSumFinEquiv

theorem decode_mul (A B : Sq K (m+n)) : decode (A*B) = decode A * decode B :=
  (submatrix_mul_equiv A B finSumFinEquiv finSumFinEquiv finSumFinEquiv).symm

omit [Field K] in
theorem decode_transpose (A : Sq K (m+n)) : decode Aᵀ = (decode A)ᵀ := rfl

theorem decode_add (A B : Sq K (m+n)) : decode (A+B) = decode A + decode B := rfl

theorem decode_alt (h : Alt A) : Alt (decode A) :=
  ⟨fun _ => h.diag _,fun _ _ => h.skew _ _⟩

theorem apply_append (A : Sq K m) (xs ys : Program K m) :
    applyList A (xs++ys) = applyList (applyList A xs) ys := List.foldl_append

theorem liftMap_cell (g : Fin k → Fin m) (R : Rect K k m) (i j : Fin m) :
    liftMap g R i j = (if i = j then 1 else 0) +
      ∑ t, if g t = i then R t j else 0 := by
  simp [liftMap,insertions,Matrix.mul_apply,ite_mul,one_apply]

def indices (n : ℕ) (g : Fin k → Fin m) (i : Fin k) := Fin.castAdd n (g i)

def rows (n : ℕ) (g : Fin k → Fin m) (L : Sq K m) : Rect K k (m+n) :=
  of fun i j => if h : j.val < m then mixing L (g i) ⟨j.val,h⟩ else 0

theorem decode_lift (g : Fin k → Fin m) (L : Sq K m) (n : ℕ) :
    decode (liftMap (indices n g) (rows n g L)) =
      act (Fin n) (liftMap g (selectedRows g L)) := by
  have x (u : Fin n) (i : Fin m) : Fin.castAdd n i ≠ Fin.natAdd m u := by
    intro e; have t := congrArg Fin.val e; simp at t; omega
  have y (u : Fin n) (i : Fin m) := Ne.symm (x u i)
  have z (u : Fin n) : ¬m+u.val < m := by omega
  ext i j
  cases i <;> cases j <;>
    simp [decode,liftMap_cell,indices,rows,act,selectedRows,x,y,z,one_apply]

def linear (n : ℕ) (g : Fin k → Fin m) (L : Sq K m) : Instruction K (m+n) :=
  .many k (indices n g) (rows n g L)

theorem linear_exact (a : Sparse (mask D) L) (t : Chosen D g) (A : Sq K (m+n)) :
    decode (Instruction.apply A (linear n g L)) =
      (act (Fin n) L)ᵀ * decode A * act (Fin n) L := by
  rw [linear,Instruction.apply,decode_mul,decode_mul,decode_transpose,decode_lift,
    (sparse_effect a t).eq]

def linearRun (n : ℕ) (g : Fin k → Fin m) (L : Sq K m) :
    Result (Instruction K (m+n)) :=
  let b := tabulate (Bound.given k) fun i => ⟨Fin.castAdd n (g i),1+2+1⟩
  let r := tabulate (Bound.given k) fun i => tabulate (Bound.given (m+n)) fun j =>
    ⟨if h : j.val < m then mixing L (g i) ⟨j.val,h⟩ else 0,
      1+1+1+1+2+5+2+1+1+1+1+1⟩
  ⟨.many k b.value (of r.value),1+1+b.cost+1+r.cost+4⟩

theorem linear_run (n : ℕ) (g : Fin k → Fin m) (L : Sq K m) :
    (linearRun n g L).value = linear n g L ∧
    (linearRun n g L).cost ≤ 64*((m+n+1)*k+1) := by
  simp only [linearRun,tabulate_uniform]
  refine ⟨rfl,?_⟩
  unfold loopCost
  nlinarith

end
end FastLDMI.Material.Pending
