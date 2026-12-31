import Rank2.Forest.Atoms

/-! Four scalar registers compile path tests to fixed-width matrices.
The first two registers carry the two terms of the final comparison.
The last two accumulate a local polynomial and one monomial. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Rank2.Forest.Circuit

inductive Step (α : Type)
  | duplicate
  | start
  | times (p : α)
  | collect (b : Bool)
  | finish
  | exchange
  | result (b : Bool)
  | nop

variable {α K : Type} [Field K]

def direction (b : Bool) : Atom α := if b then .minus else .one

def Step.matrix : Step α → Matrix (Fin 4) (Fin 4) (Atom α)
  | .duplicate => !![.one,.one,.zero,.zero;
                     .zero,.zero,.zero,.zero;
                     .zero,.zero,.zero,.zero;
                     .zero,.zero,.zero,.zero]
  | .start => !![.one,.zero,.zero,.one;
                 .zero,.one,.zero,.zero;
                 .zero,.zero,.one,.zero;
                 .zero,.zero,.zero,.zero]
  | .times p => !![.one,.zero,.zero,.zero;
                   .zero,.one,.zero,.zero;
                   .zero,.zero,.one,.zero;
                   .zero,.zero,.zero,.ref p]
  | .collect b => !![.one,.zero,.zero,.zero;
                     .zero,.one,.zero,.zero;
                     .zero,.zero,.one,.zero;
                     .zero,.zero,direction b,.zero]
  | .finish => !![.zero,.zero,.zero,.zero;
                  .zero,.one,.zero,.zero;
                  .one,.zero,.zero,.zero;
                  .zero,.zero,.zero,.zero]
  | .exchange => !![.zero,.one,.zero,.zero;
                    .one,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero]
  | .result b => !![direction b,.zero,.zero,.zero;
                    .one,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero;
                    .zero,.zero,.zero,.zero]
  | .nop => !![.one,.zero,.zero,.zero;
               .zero,.one,.zero,.zero;
               .zero,.zero,.one,.zero;
               .zero,.zero,.zero,.one]

def Step.value (x : α → K) (p : Step α) := p.matrix.map (Atom.value x)

structure Registers (K : Type) where
  acc : K
  saved : K
  poly : K
  term : K

def Registers.row (r : Registers K) : Matrix Unit (Fin 4) K :=
  Matrix.of fun _ => ![r.acc,r.saved,r.poly,r.term]

def Step.run (x : α → K) (r : Registers K) : Step α → Registers K
  | .duplicate => ⟨r.acc,r.acc,0,0⟩
  | .start => ⟨r.acc,r.saved,r.poly,r.acc⟩
  | .times p => ⟨r.acc,r.saved,r.poly,r.term*x p⟩
  | .collect b => ⟨r.acc,r.saved,r.poly+r.term*sign b,0⟩
  | .finish => ⟨r.poly,r.saved,0,0⟩
  | .exchange => ⟨r.saved,r.acc,0,0⟩
  | .result b => ⟨r.acc*sign b+r.saved,0,0,0⟩
  | .nop => r

@[simp] theorem direction_value (x : α → K) (b : Bool) :
    Atom.value x (direction b) = sign b := by cases b <;> rfl

theorem step_eq (x : α → K) (r : Registers K) (p : Step α) :
    r.row * p.value x = (p.run x r).row := by
  ext i j
  cases p <;> fin_cases j <;>
    simp [Registers.row,Step.run,Step.value,Step.matrix,Matrix.mul_apply,
      Fin.sum_univ_succ,Atom.value]
  all_goals exact Or.inl (direction_value _ _)

def run (x : α → K) (r : Registers K) : List (Step α) → Registers K
  | [] => r
  | p::l => run x (p.run x r) l

theorem run_append (x : α → K) (r : Registers K) (l k : List (Step α)) :
    run x r (l++k) = run x (run x r l) k := by
  induction l generalizing r with
  | nil => rfl
  | cons p l ih => rw [List.cons_append,run,run,ih]

theorem run_eq (x : α → K) (r : Registers K) (l : List (Step α)) :
    r.row * (l.map (Step.value x)).prod = (run x r l).row := by
  induction l generalizing r with
  | nil => simp [run]
  | cons p l ih => rw [List.map_cons,List.prod_cons,← Matrix.mul_assoc,step_eq,run,ih]

end Rank2.Forest.Circuit
