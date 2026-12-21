import WLMI.Products.IndexedCost

/-! # Reading an addressed row, one entry at a time -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}

abbrev Vec (K : Type) (P : ℕ) := Fin P → K
abbrev Job (K : Type) := Row K × ℕ × ℕ
abbrev Tasks (K : Type) (P : ℕ) := Fin P → Job K

def access (hp : 0 < P) (v : Vec K P) (q : Job K) (i : ℕ) :=
  v (addr hp (q.2.1+q.2.2*i))

def value (hp : 0 < P) (v : Vec K P) (q : Job K) := dot (access hp v q) q.1

theorem fold_dot (g : ℕ → K) (l : Row K) (y : K) :
    l.foldl (fun u j => u+j.2*g j.1) y = y + dot g l := by
  induction l generalizing y with
  | nil => simp [dot]
  | cons j js ih => rw [List.foldl_cons,ih,add_assoc]; simp [dot]

def dotStep (hp : 0 < P) :
    Build K (fun z : (Vec K P × Job K) × (ℕ × K) × Row K × K =>
      z.2.2.2 + z.2.1.2 * access hp z.1.1 z.1.2 z.2.1.1) 100 := by
  apply Build.limit
  · unfold access
    indexes
  · decide

def dotCode (hp : 0 < P) :
    Meter K (fun z : Vec K P × Job K => value hp z.1 z.2)
      (fun z => 10+z.2.1.length*103) := by
  let p := Meter.traverse (h:=fun (z : Vec K P × Job K) (j : ℕ × K) (y : K) =>
      y+j.2*access hp z.1 z.2 j.1) (atom .snd).proj₁ (atom .kzero) (dotStep hp)
  refine (p.equal ?_).weaken ?_
  · intro z
    rw [fold_dot,zero_add]; rfl
  · intro z; omega

def applyTasks (hp : 0 < P) (v : Vec K P) (t : Tasks K P) : Vec K P :=
  fun i => value hp v (t i)

def work (t : Tasks K P) := ∑ i, (t i).1.length

def tasksMeter (hp : 0 < P) :
    Meter K (fun z : Vec K P × Tasks K P => applyTasks hp z.1 z.2)
      (fun z => 1+P*50+work z.2*103) := by
  let step : Build K (fun z : (Vec K P × Tasks K P) × Fin P =>
      (z.1.1,z.1.2 z.2)) 20 := by
    apply Build.limit
    · indexes
    · decide
  apply (Meter.tabulate (f:=fun (z : Vec K P × Tasks K P) (i : Fin P) => value hp z.1 (z.2 i))
    (step.meter.seq (dotCode hp))).weaken
  intro z
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ←sum_mul,work]
  omega

def doTasks (hp : 0 < P) (v : Vec K P) (t : Tasks K P) : Vec K P :=
  (tasksMeter hp).stopped (1+P*153) Prod.fst (v,t)

def tasksCode (hp : 0 < P) :
    Build K (fun z : Vec K P × Tasks K P => doTasks hp z.1 z.2)
      (12+P*459) :=
  ((tasksMeter hp).cap (1+P*153) (atom .fst)).limit (by omega)

theorem doTasks_eq (hp : 0 < P) (v : Vec K P) (t : Tasks K P) (e : work t ≤ P) :
    doTasks hp v t = applyTasks hp v t :=
  (tasksMeter hp).before (1+P*153) Prod.fst (v,t) (by dsimp only; omega)

mirror_code WLMI.Design.Power.dotStep
mirror_code WLMI.Design.Power.dotCode
mirror_code WLMI.Design.Power.tasksMeter
mirror_code WLMI.Design.Power.tasksCode

end Power
end WLMI.Design
