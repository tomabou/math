import FastLDMI.Execution.Number.Interpreter

/-! Simultaneous correctness of the returned data and of the event count for every input, including empty arrays and scans. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

variable {f : A → B}

theorem number_exact (p : Code n f) (x : A) :
    (runNumber p x).Emits (f x) (p.time x) := by
  induction p with
  | atom a => rw [runNumber,Code.time]; exact numberAtom_exact a x
  | pair _ _ u v => rw [runNumber,Code.time]; exact (u x).paired (v x)
  | seq _ _ u v => rw [runNumber,Code.time]; exact (u x).compose (v _)
  | bind _ _ u v => rw [runNumber,Code.time]; exact (u x).keep (v _)
  | branch _ _ _ e u v => rw [runNumber,Code.time]; exact (e x).cond (u x) (v x)
  | option _ a b e u v =>
    rw [runNumber,Code.time]
    refine Emits.option (q:=fun _ => runNumber a x) (v:=fun i => runNumber b (x,i))
      (e x) (u x) (fun i => v (x,i))
  | table _ _ h => rw [runNumber,Code.time]; exact numberTable_exact (fun i => h (x,i))
  | mask _ _ h => rw [runNumber,Code.time]; exact numberMask_exact (fun i => h (x,i))
  | forward _ _ _ u v =>
    rw [runNumber,Code.time]
    exact numberForward_exact (u x) (fun y i => v ((x,i),y))
  | backward _ _ _ u v =>
    rw [runNumber,Code.time]
    exact numberBackward_exact (u x) (fun i y => v ((x,i),y))
  | tree _ _ _ _ _ _ _ _ a b c d e f g h =>
    rw [runNumber,Code.time]
    exact numberTree_exact (a x) (b x) (c x) (d x) (e x) (f x) (g x) (h x)

theorem number_iff (p : Code n f) (x : A) (y : B) (t : ℕ) :
    p.run x y t ↔ (runNumber p x).Emits y t := by
  obtain ⟨v,k⟩ := number_exact p x
  rw [Code.run,Emits,v,k]
  exact and_congr eq_comm eq_comm

theorem number_bound (p : Code n f) (x : A) : (runNumber p x).events.length ≤ n :=
  (number_exact p x).2.trans_le (p.time_le x)

theorem prog_exact (p : Prog f) (x : A) : (runProg p x).Emits (f x) (p.time x) :=
  number_exact p.code x

theorem prog_bound (p : Prog f) (x : A) : (runProg p x).events.length ≤ p.bound :=
  number_bound p.code x

end FastLDMI.Steps
