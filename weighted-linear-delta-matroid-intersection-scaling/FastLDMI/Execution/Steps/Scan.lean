import FastLDMI.Execution.Steps.ScanAtom
import FastLDMI.Execution.Steps.State
import FastLDMI.Execution.Steps.Array

/-!
# Evaluating the first-contact language

The expression for the next argument, the test, or the new accumulator
is always evaluated by a recursive call. The interpreter does not apply
the program's specification function, and does not read the bound index.
-/

open LDMI
namespace FastLDMI.Steps
open Scan.Machine Evaluation

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K] {d : Axis V}

def runScan {A B : Type} {n : ℕ} {f : A → B} (p : Code d K n f) (x : A) : Evaluation B :=
  match p with
  | .atom a => scanAtom a x
  | .pair a b => paired (runScan a x) (runScan b x)
  | .seq a b => compose (runScan a x) (fun y => runScan b y)
  | .bind a b => keep x (runScan a x) (fun y => runScan b y)
  | .branch t a b => Evaluation.cond (runScan t x) (fun _ => runScan a x) (fun _ => runScan b x)
  | .option t a b => option (runScan t x) (fun _ => runScan a x) (fun y => runScan b (x,y))
  | .tab a => array d (fun i => runScan a (x,i))
  | .fold a b => accumulate d (runScan a x) (fun y i => runScan b ((x,i),y))
  | .record a b c e f g h k => snapshot (runScan a x) (runScan b x)
      (runScan c x) (runScan e x) (runScan f x) (runScan g x) (runScan h x) (runScan k x)
  | .cap a _ => runScan a x

variable {A B : Type} {n : ℕ} {f : A → B}

theorem scan_exact (p : Code d K n f) (x : A) : (runScan p x).Emits (f x) (p.time x) := by
  induction p with
  | atom a => rw [runScan,Code.time]; exact scanAtom_exact a x
  | pair _ _ u v => rw [runScan,Code.time]; exact (u x).paired (v x)
  | seq _ _ u v => rw [runScan,Code.time]; exact (u x).compose (v _)
  | bind _ _ u v => rw [runScan,Code.time]; exact (u x).keep (v _)
  | branch _ _ _ e u v => rw [runScan,Code.time]; exact (e x).cond (u x) (v x)
  | option _ a b e u v =>
    rw [runScan,Code.time]
    refine Emits.option (q:=fun _ => runScan a x) (v:=fun i => runScan b (x,i))
      (e x) (u x) (fun i => v (x,i))
  | tab _ u => rw [runScan,Code.time]; exact array_exact d (fun i => u (x,i))
  | fold _ _ u v =>
    rw [runScan,Code.time]
    exact (u x).accumulate (fun y i => v ((x,i),y))
  | record _ _ _ _ _ _ _ _ p q r s t u v w =>
    rw [runScan,Code.time]
    exact snapshot_exact (p x) (q x) (r x) (s x) (t x) (u x) (v x) (w x)
  | cap _ _ u => rw [runScan,Code.time]; exact u x

theorem scan_iff (p : Code d K n f) (x : A) (y : B) (t : ℕ) :
    p.run x y t ↔ (runScan p x).Emits y t := by
  obtain ⟨v,e⟩ := scan_exact p x
  rw [Code.run,Emits,v,e]
  exact and_congr eq_comm eq_comm

theorem scan_bound (p : Code d K n f) (x : A) : (runScan p x).events.length ≤ n :=
  (scan_exact p x).2.trans_le (p.bounded x)

end FastLDMI.Steps
