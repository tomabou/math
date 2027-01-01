import FastLDMI.Execution.Steps.Scan
import FastLDMI.Execution.Steps.MicroAtom
import FastLDMI.Execution.Steps.Bitmap

/-!
# Evaluating the finite array language for the price forest

The expression for the next argument, the test, or the new accumulator
is always evaluated by a recursive call. The interpreter does not apply
the program's specification function, and does not read the bound index.
-/

namespace FastLDMI.Steps
open Micro Evaluation

variable {K : Type} [Field K] [DecidableEq K]

def runMicro {A B : Type} {n : ℕ} {f : A → B} (p : Code K n f) (x : A) : Evaluation B :=
  match p with
  | .atom a => microAtom a x
  | @Code.scan _ _ _ _ _ _ _ _ _ _ a => runScan a x
  | .pair a b => paired (runMicro a x) (runMicro b x)
  | .seq a b => compose (runMicro a x) (fun y => runMicro b y)
  | .bind a b => keep x (runMicro a x) (fun y => runMicro b y)
  | .branch t a b => Evaluation.cond (runMicro t x) (fun _ => runMicro a x) (fun _ => runMicro b x)
  | .option t a b => option (runMicro t x) (fun _ => runMicro a x) (fun y => runMicro b (x,y))
  | .cases t a b => either (runMicro t x) (fun y => runMicro a (x,y)) (fun y => runMicro b (x,y))
  | .tab d a => array d (fun i => runMicro a (x,i))
  | @Code.mask _ _ _ _ _ _ _ d _ a => bitmap d (fun i => runMicro a (x,i))
  | .fold d a b => accumulate d (runMicro a x) (fun y i => runMicro b ((x,i),y))
  | .cap a _ => runMicro a x

variable {A B : Type} {n : ℕ} {f : A → B}

theorem micro_exact (p : Code K n f) (x : A) : (runMicro p x).Emits (f x) (p.time x) := by
  induction p with
  | atom a => rw [runMicro,Code.time]; exact microAtom_exact a x
  | scan q => rw [runMicro,Code.time]; exact scan_exact q x
  | pair _ _ u v => rw [runMicro,Code.time]; exact (u x).paired (v x)
  | seq _ _ u v => rw [runMicro,Code.time]; exact (u x).compose (v _)
  | bind _ _ u v => rw [runMicro,Code.time]; exact (u x).keep (v _)
  | branch _ _ _ e u v => rw [runMicro,Code.time]; exact (e x).cond (u x) (v x)
  | option _ a b e u v =>
    rw [runMicro,Code.time]
    refine Emits.option (q:=fun _ => runMicro a x) (v:=fun i => runMicro b (x,i))
      (e x) (u x) (fun i => v (x,i))
  | cases t a b e u v =>
    rw [runMicro,Code.time]
    exact Emits.either (q:=fun i => runMicro a (x,i)) (v:=fun i => runMicro b (x,i))
      (e x) (fun i => u (x,i)) (fun i => v (x,i))
  | tab d _ u => rw [runMicro,Code.time]; exact array_exact d (fun i => u (x,i))
  | mask d _ u => rw [runMicro,Code.time]; exact bitmap_exact d (fun i => u (x,i))
  | fold _ _ _ u v =>
    rw [runMicro,Code.time]
    exact (u x).accumulate (fun y i => v ((x,i),y))
  | cap _ _ u => rw [runMicro,Code.time]; exact u x

theorem micro_iff (p : Code K n f) (x : A) (y : B) (t : ℕ) :
    p.run x y t ↔ (runMicro p x).Emits y t := by
  obtain ⟨v,e⟩ := micro_exact p x
  rw [Code.run,Emits,v,e]
  exact and_congr eq_comm eq_comm

theorem micro_bound (p : Code K n f) (x : A) : (runMicro p x).events.length ≤ n :=
  (micro_exact p x).2.trans_le (p.bounded x)

end FastLDMI.Steps
