import GMP.Screen.Run

/-! # Explicit initialization of parents, sizes and the output mask -/

namespace GMP.Screen

open GMP.Execution GMP.Execution.ScalarTrace GMP.Reduction.ArrayCode

variable {X Y : Type}

theorem one_cell (d : Format K false Y) (h : d.width = 1) (v : Y) (n : ℕ) :
    erase (fillCells d v n) = Cost.alloc n v := by
  have e := fillCells_le d v n
  have u := e.upper
  rw [h,one_mul] at u
  rw [← fill_eq]
  exact Prod.ext e.result (Nat.le_antisymm u e.lower)

theorem run_extend (d : Format K false Y) (h : d.width = 1)
    (n : V X ℕ) (v : V X Y) (x : X) :
    run (.extend d n v) x = keep x (Cost.alloc (n.run x) (v.run x)) := by
  rw [← one_cell d h]
  rfl

def initStep : P (ℕ × X × Array ℕ) (X × Array ℕ) :=
  .bind (.value .index (.fst .arg))
    (.update .index (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg))

def parents (n : V X ℕ) : P X (X × Array ℕ) :=
  .pipe (.extend .index n (number 0)) (.loop (.comp (.fst .arg) n) initStep)

def forest (n : V X ℕ) : P X (X × Cells) :=
  .pipe (parents n) <|
  .pipe (.extend .index (.comp (.fst .arg) n) (number 1)) <|
  .value .assoc

def start (n m : V X ℕ) : P X (X × Greedy.Working) :=
  .pipe (forest n) <|
  .output (.extend .bit (.comp (.fst .arg) m) (flag false)) .assoc

theorem initStep_run (j : ℕ) (z : X × Array ℕ) :
    run initStep (j,z) = keep z.1 (tabStep Cost.ret j z.2) := rfl

theorem parents_run (n : V X ℕ) (x : X) :
    run (parents n) x = keep x (tabulate (n.run x) Cost.ret) := by
  have h (r : ℕ) (a : Array ℕ) :
      Cost.loop r (fun i (z : X × Array ℕ) => run initStep (i,z)) (x,a) =
        keep x (Cost.loop r (tabStep Cost.ret) a) := by
    simp only [initStep_run]
    exact carry_loop (fun i _ => tabStep Cost.ret i) r x a
  have init := run_extend (.index (F := K)) rfl n (number 0) x
  simp only [parents,run_pipe,Cost.bind,init,run_loop,ReadView.run,keep,h]
  rfl

theorem forest_run (n : V X ℕ) (x : X) :
    run (forest n) x = keep x (Greedy.start (n.run x)) := by
  have init := run_extend (.index (F := K)) rfl
    (.comp (.fst (.arg (X := X × Array ℕ))) n) (number 1)
  simp only [forest,run_pipe,Cost.bind,parents_run,keep,init,run_value,ReadView.run,Transfer.run]
  rfl

theorem start_run (n m : V X ℕ) (x : X) :
    run (start n m) x =
      keep x (Cost.bind (Greedy.start (n.run x)) fun s =>
        keep s (Cost.alloc (m.run x) false)) := by
  have init := run_extend (.bit (F := K)) rfl
    (.comp (.fst (.arg (X := X × Cells))) m) (flag false)
  simp only [start,run_pipe,run_output,Cost.bind,forest_run,keep,init,ReadView.run,Transfer.run]
  rfl

end GMP.Screen
