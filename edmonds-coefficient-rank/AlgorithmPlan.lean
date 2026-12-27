import AlgorithmWork

/-!
# Computing loop bounds and scalar capacities from the dimensions

The two preliminary programs are fixed before the dimensions are given.
For the general field computation and direct rational computation the
input dimensions are r, c and n. For binary simulation add the input
word width. Each program constructs the number of score passes Q, the
grid length g and the scalar capacity J. Direct arithmetic can ignore J.
The proofs bound the preliminary steps and peak counter values in
addition to the work of all operations on matrix entries.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Algorithm

variable {d : ℕ}

def fieldSizes (s : Budget d) (L r c n : ℕ) : ℕ × ℕ × ℕ :=
  let g := gridSize s n
  (count s n, g, auxBudget s L r c n g + g)

def binarySizes (s : Budget d) (L r c n w : ℕ) : ℕ × ℕ × ℕ :=
  (count s n, gridSize s n, w + directCost s L r c n w)

/-- The header computes exactly the loop bounds and capacities of the
code. Its peak is the largest counter value, not a scalar height. -/
def Prepared (s : Budget d) (L : ℕ) (plan : Header.Plan) (T B : Polynomial ℕ) : Prop :=
  (∀ r c n,
    let a := plan.baseRun r c n
    a.value = fieldSizes s L r c n ∧ a.peak ≤ T.eval (r+c+n)) ∧
  (∀ r c n w,
    let a := plan.binaryRun r c n w
    a.value = binarySizes s L r c n w ∧ a.peak ≤ B.eval (r+c+n+w))

theorem plan_exists (s : Budget d) (L : ℕ) :
    ∃ (plan : Header.Plan) (T B : Polynomial ℕ),
      Prepared s L plan T B ∧
      (∀ r c n, (plan.baseRun r c n).steps +
        (costOverField s L r c n + directCost s L r c n 0) ≤ T.eval (r+c+n)) ∧
      (∀ r c n w, (plan.binaryRun r c n w).steps +
        (2*(w + directCost s L r c n w)+3 + binaryCost s L r c n w) ≤
          B.eval (r+c+n+w)) := by
  have hr := PBound.rows
  have hc := PBound.cols
  have hn := PBound.vars
  have hw := PBound.bits
  have scans := WS.pbound_count s hn
  have grid := poly_gridSize s hn
  have aux := poly_answerCost s L hr hc hn grid (.const 0) grid
  have prec := hw.add (poly_directCost s L hr hc hn hw)
  obtain ⟨a,P,ha⟩ := scans.pack grid (aux.add grid)
  obtain ⟨b,Q,hb⟩ := scans.pack grid prec
  obtain ⟨T,time⟩ := ((poly_costOverField s L hr hc hn).add
    (poly_directCost s L hr hc hn (.const 0))).bound
  have width := ((PBound.const 2).mul prec).add (.const 3)
  obtain ⟨B,bits⟩ := (width.add (poly_binaryCost s L hr hc hn hw)).bound
  refine ⟨⟨a,b⟩,P+T,Q+B,⟨?_,?_⟩,?_,?_⟩
  · intro r c n
    have h := ha ⟨r,c,n,0⟩
    rw [Polynomial.eval_add]
    exact ⟨h.1,((Nat.le_add_left _ _).trans h.2).trans (Nat.le_add_right _ _)⟩
  · intro r c n w
    have h := hb ⟨r,c,n,w⟩
    rw [Polynomial.eval_add]
    exact ⟨h.1,((Nat.le_add_left _ _).trans h.2).trans (Nat.le_add_right _ _)⟩
  · intro r c n
    let x : Dim := ⟨r,c,n,0⟩
    rw [Polynomial.eval_add]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans (ha x).2) (time x)
  · intro r c n w
    let x : Dim := ⟨r,c,n,w⟩
    rw [Polynomial.eval_add]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans (hb x).2) (bits x)

end BoundedRank.Algorithm
