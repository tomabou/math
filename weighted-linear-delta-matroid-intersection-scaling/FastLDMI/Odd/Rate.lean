import FastLDMI.Odd.Payment

/-!
# Common nonrecursive rate for terminal and internal nodes
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}

def rate (D₁ C ε : ℝ) (N u : ℕ) :=
  100000 + 200*elimRate D₁ ε N u + 4*mapRate C ε N u

theorem leaf_le (h : Realizes gk ε S T D₁ C) (K : Type) [Field K] (pos : d ≤ 8)
    (f : d+2 ≤ N) (w : N ≤ u^4) :
    leafCost gk.wide K d ≤ 20000 + 100*elimRate D₁ ε N u := by
  have y := eliminate_cost h.schur h.positive.le K (d:=d+1) f w
  have z : (d+1+1)^2 ≤ 100 := Nat.pow_le_pow_left (show d+1+1 ≤ 10 by omega) _
  have c := y.trans (Nat.mul_le_mul_left _ z)
  unfold elimCost at c
  have t : 1+systemCost d+1+3+(3+7*(d+1))+1+columnCost (d+1)+1+unpackCost d ≤ 20000 := by
    unfold systemCost columnCost unpackCost loopCost
    nlinarith
  rw [mul_comm _ 100] at c
  unfold leafCost
  omega

theorem direct_le (h : Realizes gk ε S T D₁ C) (K : Type) [Field K] (pos : d ≤ 8)
    (f : d+2 ≤ N) (w : N ≤ u^4) (p : ℕ) :
    checkCost+directCost gk.wide K d p ≤ rate D₁ C ε N u * area d p := by
  have a := Nat.mul_le_mul_left p (leaf_le h K pos f w)
  have z : p+1 ≤ area d p := by unfold area; nlinarith
  apply le_trans _ (Nat.mul_le_mul_left _ z)
  unfold checkCost directCost loopCost rate
  nlinarith

variable [DecidableEq K]

theorem overhead_le (h : Realizes gk ε S T D₁ C) (v : P.Valid) (pos : 8 < d)
    (f : d+2 ≤ N) (w : N ≤ u^4) :
    overhead gk.wide gk.menu P ≤ rate D₁ C ε N u * area d p := by
  let b := (prepare gk.wide P).value
  have y := (prepare_ok h.schur.good v).progress v pos
  have l : b.left.size ≤ d := y.1.le
  have r : b.right.size ≤ d := y.2.le
  have c := area_elim h K f w p
  have a := prepare_cost h.schur.good P
  have b₁ := Partition.first_le l
  have b₂ := Partition.second_le h (by omega) r (by omega) w
  have b₃ := Partition.join_le h (by omega) l r (by omega) w
  have := area_pos d p
  change checkCost+(prepare gk.wide P).cost+progressCost+
    1+b.firstCost+1+b.secondCost gk.menu+1+1+1+b.joinCost gk.menu ≤ _
  unfold rate checkCost progressCost
  rw [Nat.add_mul] at b₂ b₃
  rw [Nat.mul_assoc 3] at b₃
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 200,Nat.mul_assoc 4]
  omega

end
end FastLDMI.Odd
