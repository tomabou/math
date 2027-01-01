import FastLDMI.Execution.Control.Cursor

/-! Attach operand lists to the very events returned by the numerical interpreter. The selected branches and the values passed to continuations come from that interpreter. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

def cells (p : Fin m → Evaluation B) (z : Fin m → Sheet) : Sheet :=
  letI := addressEq (numberRange m)
  loop id (deposit p) (fun _ => z) (fun _ => none)

theorem erase_cells {p : Fin m → Evaluation B} {z : Fin m → Sheet}
    (h : ∀ i, erase (z i) = (p i).events) :
    erase (cells p z) = (numberTable p).events := by
  letI := addressEq (numberRange m)
  exact erase_loop (key:=id) (step:=deposit p) (z:=fun _ => z) (fun _ i => h i)
    ⟨fun _ => none,[]⟩

theorem within_cells {p : Fin m → Evaluation B} {z : Fin m → Sheet} (hb : m ≤ b)
    (h : ∀ i, Within b (z i)) : Within b (cells p z) :=
  within_loop (ok:=fun _ => True) hb trivial (fun _ i _ => ⟨h i,trivial⟩)

def sheet {A B : Type} {n : ℕ} {f : A → B} (p : Code n f) (x : A) : Sheet :=
  match p with
  | .atom a => mark (numberAtom a x).events (arguments a x)
  | .pair a b => sheet a x ++ sheet b x ++ mark [.store,.store]
  | .seq a b => sheet a x ++ mark [.jump] ++ sheet b (runNumber a x).value
  | .bind a b => sheet a x ++ mark [.store,.store,.jump] ++ sheet b (x,(runNumber a x).value)
  | .branch a b c =>
    sheet a x ++ mark [.branch] ++ (if (runNumber a x).value then sheet b x else sheet c x)
  | .option a b c =>
    sheet a x ++ mark [.tag,.branch,.load] ++
      (match (runNumber a x).value with
        | none => sheet b x
        | some i => sheet c (x,i))
  | .table _ p => cells (fun i => runNumber p (x,i)) (fun i => sheet p (x,i))
  | .mask _ p => cells (fun i => runNumber p (x,i)) (fun i => sheet p (x,i))
  | .forward _ a p =>
    sheet a x ++ loop id (fun y i => runNumber p ((x,i),y))
      (fun y i => sheet p ((x,i),y)) (runNumber a x).value
  | .backward _ a p =>
    sheet a x ++ loop Fin.rev (fun y i => runNumber p ((x,i.rev),y))
      (fun y i => sheet p ((x,i.rev),y)) (runNumber a x).value
  | .tree a b c d e f g h =>
    sheet a x ++ sheet b x ++ sheet c x ++ sheet d x ++ sheet e x ++ sheet f x ++
    sheet g x ++ sheet h x ++ mark [.store,.store,.store,.store,.store,.store,.store,.store]

end FastLDMI.Steps.Arithmetic
