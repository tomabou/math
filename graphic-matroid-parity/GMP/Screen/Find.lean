import GMP.Screen.Run

/-! # Charging the parent walks at all four endpoints -/

namespace GMP.Screen

open GMP.Execution GMP.Reduction.ArrayCode

variable {X : Type}

/-- Return the parent together with the test for a fixed point. -/
def seek (a : V X (Array ℕ)) : P (ℕ × X × ℕ) ((X × ℕ) × Bool) :=
  .bind (.read .index (.comp (.fst (.snd .arg)) a) (.snd (.snd .arg)) (number 0)) <|
  .bind (.idx .eq (.snd .arg) (.snd (.snd (.fst .arg)))) <|
  .value (.split (.split (.comp .snd .fst) .arg) .arg)

def root (a : V X (Array ℕ)) (v : V X ℕ) : P X (X × ℕ) :=
  .bind (.size a) <|
  .input (.save .index (.comp (.fst .arg) v)) <|
  .output (.untilFlag (.snd (.fst .arg)) (seek (.comp (.fst .arg) a))) (.split .fst .arg)

def endpoints (a : V X (Array ℕ)) (e : V X Edge) : P X (X × Edge) :=
  .pipe (root a (.fst e)) <|
  .pipe (root (.comp (.fst .arg) a) (.comp (.fst .arg) (.snd e))) <|
  .value .assoc

def locate (a : V X (Array ℕ)) (p : V X Pair) : P X (X × Pair) :=
  .pipe (endpoints a (.fst p)) <|
  .pipe (endpoints (.comp (.fst .arg) a) (.comp (.fst .arg) (.snd p))) <|
  .value .assoc

theorem seek_run (a : V X (Array ℕ)) (i : ℕ) (z : X × ℕ) :
    run (seek a) (i,z) = Greedy.carried z.1 (Greedy.seek (a.run z.1) i z.2) := rfl

theorem root_run (a : V X (Array ℕ)) (v : V X ℕ) (x : X) :
    run (root a v) x = keep x (Greedy.root (a.run x) (v.run x)) := by
  have stop (y : X × ℕ) (i : ℕ) :
      run (.untilFlag (.snd (.fst .arg)) (seek (.comp (.fst .arg) a))) (y,i) =
        keep y (Cost.repeatUntil y.2 (Greedy.seek (a.run y.1)) i) := by
    simp only [run_stop,ReadView.run,seek_run]
    exact Greedy.carry_until (fun j (z : X × ℕ) => Greedy.seek (a.run z.1) j) y.2 0 y i
  simp only [root,run_bind,run_input,run_output,Transfer.run,ReadView.run,stop]
  rfl

theorem endpoints_run (a : V X (Array ℕ)) (e : V X Edge) (x : X) :
    run (endpoints a e) x = keep x (Greedy.side (a.run x) (e.run x)) := by
  simp only [endpoints,run_pipe,Cost.bind,root_run,keep,ReadView.run,run_value,Transfer.run]
  rfl

theorem locate_run (a : V X (Array ℕ)) (p : V X Pair) (x : X) :
    run (locate a p) x = keep x (Greedy.locate (a.run x) (p.run x)) := by
  simp only [locate,run_pipe,Cost.bind,endpoints_run,keep,ReadView.run,run_value,Transfer.run]
  rfl

end GMP.Screen
