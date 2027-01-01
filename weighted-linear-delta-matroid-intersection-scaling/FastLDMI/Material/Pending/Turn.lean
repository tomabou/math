import FastLDMI.Material.Pending.Decode

/-!
# Two modified rows for one singleton turn

The second instruction writes an alternating pair. It does not
require a test for a pre-existing zero entry.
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

def pairIndex (b : Fin m) (u : Fin n) (i : Fin 2) : Fin (m+n) :=
  if i = 0 then finSumFinEquiv (inl b) else finSumFinEquiv (inr u)

def pairRows (K : Type) [Field K] (b : Fin m) (u : Fin n) : Rect K 2 (m+n) :=
  of fun i j =>
    let x : K := if finSumFinEquiv (inl b) = j then 1 else 0
    let y : K := if finSumFinEquiv (inr u) = j then 1 else 0
    if i = 0 then y - x else -y

def link (K : Type) [Field K] (b : Fin m) (u : Fin n) : Ink K (m+n) :=
  ⟨finSumFinEquiv (inl b),finSumFinEquiv (inr u),1⟩

def swap (K : Type) [Field K] (b : Fin m) (u : Fin n) : Program K (m+n) :=
  [.many 2 (pairIndex b u) (pairRows K b u), .add (link K b u)]

theorem decode_fresh (K : Type) [Field K] (b : Fin m) (u : Fin n) :
    decode (liftMap (pairIndex b u) (pairRows K b u)) = fresh K b u := by
  ext x y
  simp only [decode,submatrix_apply,liftMap_cell,Fin.sum_univ_two,pairRows,pairIndex,
    of_apply,Equiv.apply_eq_iff_eq,if_true,one_ne_zero,if_false,
    fresh,sub_apply,add_apply,one_apply,vecMulVec_apply,Pi.sub_apply,Star.delta,
    ite_mul,one_mul,zero_mul]
  by_cases e : inr u = x <;> simp only [e,if_true,if_false,neg_zero,sub_eq_add_neg,add_assoc]

theorem decode_link (A : Sq K (m+n)) (b : Fin m) (u : Fin n) :
    decode (paint A (link K b u)) = decode A + tie K b u := by
  ext x y
  simp only [decode,submatrix_apply,paint_eq,amount,link,Equiv.apply_eq_iff_eq,
    add_apply,tie,spoke,sub_apply,vecMulVec_apply,Star.delta,ite_mul,one_mul,
    zero_mul,ite_and]
  simp [eq_comm]

theorem swap_exact (A : Sq K (m+n)) (b : Fin m) (u : Fin n) :
    decode (applyList A (swap K b u)) = relocate (decode A) b u := by
  simp only [swap,applyList,List.foldl_cons,List.foldl_nil,Instruction.apply,decode_link,
    decode_mul,decode_transpose,decode_fresh,relocate]

def swapRun (b : Fin m) (u : Fin n) (tail : Program K (m+n)) :
    Result (Program K (m+n)) :=
  let x := tabulate (Bound.given 2) fun i => ⟨pairIndex b u i,1+1+1+1+1+1⟩
  let y := tabulate (Bound.given 2) fun i => tabulate (Bound.given (m+n)) fun j =>
    ⟨pairRows K b u i j,1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1⟩
  ⟨.many 2 x.value (of y.value) :: .add (link K b u) :: tail,
    1+1+1+x.cost+1+y.cost+4+2+3+1+2+2+2⟩

theorem swap_run (b : Fin m) (u : Fin n) (tail : Program K (m+n)) :
    (swapRun b u tail).value = swap K b u ++ tail ∧
    (swapRun b u tail).cost ≤ 128*(m+n+1) := by
  simp only [swapRun,tabulate_uniform]
  refine ⟨rfl,?_⟩
  unfold loopCost
  omega

end
end FastLDMI.Material.Pending
