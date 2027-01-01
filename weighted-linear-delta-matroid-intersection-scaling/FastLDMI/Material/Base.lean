import FastLDMI.Material.Compiler

/-! # Fresh allocation and output restriction at chunk boundaries -/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}
variable {G : Sq K m}

theorem preserve_alt (a : Alt A) (B : Sq K n) : Alt (Bᵀ * A * B) := by
  apply Star.alt_of_quad
  intro z
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

theorem instruction_alt (a : Alt G) (v : Instruction K m) : Alt (v.apply G) := by
  cases v with
  | add => exact paint_alt a _
  | ordinary | many => exact preserve_alt a _

theorem result_alt (a : Alt G) (xs : Program K m) : Alt (applyList G xs) := by
  induction xs generalizing G with
  | nil => exact a
  | cons v xs ih => exact ih (instruction_alt a v)

def base (_h : m ≤ n) (G : Sq K m) : Sq K n :=
  of fun i j => if x : i.val < m then
    if y : j.val < m then G ⟨i.val,x⟩ ⟨j.val,y⟩ else 0 else 0

theorem base_core (h : m ≤ n) (G : Sq K m) : (firstAxes h).core (base h G) = G := by
  ext i j; simp [Layout.core,firstAxes,base]

theorem base_free (h : m ≤ n) (G : Sq K m) : Free (base h G) m := by
  intro j w i
  simp [base,not_lt.mpr w]

theorem base_alt (h : m ≤ n) (a : Alt G) : Alt (base h G) := by
  constructor
  · intro i; simp [base,a.diag]
  · intro i j
    by_cases x : i.val < m <;> by_cases y : j.val < m <;> simp [base,x,y]
    exact a.skew _ _

def allocate (h : m ≤ n) (G : Sq K m) : Result (Sq K n) :=
  let x := tabulate (Bound.given n) fun i => tabulate (Bound.given n) fun j =>
    ⟨base h G i j,1+1+1+1+1+1+5+1⟩
  ⟨of x.value,x.cost⟩

def readCore (h : m ≤ n) (A : Sq K n) : Result (Sq K m) :=
  let x := tabulate (Bound.given m) fun i => tabulate (Bound.given m) fun j =>
    ⟨A (Fin.castLE h i) (Fin.castLE h j),1+1+5⟩
  ⟨of x.value,x.cost⟩

theorem allocate_eq (h : m ≤ n) (G : Sq K m) :
    allocate h G = ⟨base h G,rowCost n n 12⟩ := by
  simp only [allocate,tabulate_uniform]; rfl

omit [Field K] in
theorem readCore_eq (h : m ≤ n) (A : Sq K n) :
    readCore h A = ⟨(firstAxes h).core A,rowCost m m 7⟩ := by
  simp only [readCore,tabulate_uniform]; rfl

end
end FastLDMI.Material
