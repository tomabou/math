import FastLDMI.Odd.Readout

/-!
# A complete chain solve and the physical readout

The long dimension is the number of physical axes. The two
products for a chain have inner width equal to its common support
bound, including when many requests have the same support.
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

def coefficients (x : Solutions K m p) : Rect K m p := of fun j i => (x i).1 j

theorem expanded (g : Fin m → Fin d) (x : Solutions K m p) (i : Fin p) (j : Fin d) :
    ((embedding (K:=K) g)ᵀ * coefficients x) j i = scatter g (x i).1 j := by
  simp only [mul_apply,transpose_apply,coefficients,of_apply,scatter,vecMul,dotProduct,mul_comm]

theorem transformed (g : Fin m → Fin d) (x : Solutions K m p) (A : Sq K d)
    (i : Fin p) (j : Fin d) :
    (A.submatrix id g * coefficients x) j i = (A *ᵥ scatter g (x i).1) j :=
  (scatter_dot g (x i).1 (A j)).symm

def outputRows (bank : Bank) (P : Problem K d p) (g : Fin m → Fin d)
    (x : Solutions K m p) : Result (Rect K p d) :=
  let f := tabulate (Bound.given m) fun j => tabulate (Bound.given p) fun i =>
    ⟨(x i).1 j,2+1+2⟩
  let E := tabulate (Bound.given d) fun i => tabulate (Bound.given m) fun j =>
    ⟨if g j = i then (1:K) else 0,2+1+1+1+1⟩
  let A := tabulate (Bound.given d) fun i => tabulate (Bound.given m) fun j =>
    ⟨P.matrix i (g j),1+2+5⟩
  let z := TimeSplit.run bank (of E.value) (of f.value)
  let w := TimeSplit.run bank (of A.value) (of f.value)
  let r := tabulate (Bound.given p) fun i => tabulate (Bound.given d) fun j =>
    ⟨if P.sets i j then z.value j i else w.value j i + (x i).2 * P.rows i j,
      1+5+1+5+5+3+1+5+1+1⟩
  ⟨of r.value,1+f.cost+1+E.cost+1+A.cost+1+z.cost+1+w.cost+1+r.cost⟩

def outputCost (bank : Bank) (K : Type) [Field K] (d m p : ℕ) :=
  1+rowsCost m p 5+1+rowsCost d m 6+1+rowsCost d m 8+1+TimeSplit.time bank K d m p+
    1+TimeSplit.time bank K d m p+1+rowsCost p d 28

theorem output_eq (h : bank.Good) (P : Problem K d p) (g : Fin m → Fin d)
    (x : Solutions K m p) :
    outputRows bank P g x = ⟨responses P (Problem.inflate g x),outputCost bank K d m p⟩ := by
  simp only [outputRows,tabulate_uniform,TimeSplit.run_eq h]
  congr 1
  ext i j
  change (if P.sets i j then ((embedding (K:=K) g)ᵀ * coefficients x) j i else
    (P.matrix.submatrix id g * coefficients x) j i + (x i).2*P.rows i j) = _
  rw [expanded,transformed]
  simp [responses,response,Problem.inflate]

variable [DecidableEq K]

def chain (s : Seed) (bank : Bank) (P : Problem K d p) (g : Fin m → Fin d) :
    Result (Rect K p d) :=
  let t := shrinkRun P g
  let x := solve s bank t.value
  let z := outputRows bank P g x.value
  ⟨z.value,1+t.cost+1+x.cost+1+z.cost⟩

def chainCost (gk : Kernels) (K : Type) [Field K] (D₁ C ε : ℝ) (N u d m p : ℕ) :=
  1+shrinkCost m p+1+price D₁ C ε N u m p+1+outputCost gk.menu K d m p

theorem chain_spec (h : Realizes gk ε S T D₁ C) (v : P.Valid) (q : Chosen D g)
    (a : P.Covers D) (f : m+2 ≤ N) (w : N ≤ u^4) :
    P.Gives (chain gk.wide gk.menu P g).value ∧
    (chain gk.wide gk.menu P g).cost ≤ chainCost gk K D₁ C ε N u d m p := by
  obtain ⟨y,z⟩ := solve_spec h (v.shrink q a) f w
  simp only [chain,shrink_eq,output_eq h.menu.good]
  refine ⟨(Problem.Correct.inflate q a y).responses,?_⟩
  unfold chainCost
  omega

end
end FastLDMI.Odd
