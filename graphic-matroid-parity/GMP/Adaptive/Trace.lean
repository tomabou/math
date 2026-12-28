import GMP.Adaptive.Compare

/-!
# Every event added by the volume test

Immediately after simplification and the first assignment, insert the
block `added d` below. The rest of the execution is exactly the one with
the chosen cutoff. This includes the last guard of the division loop.
The comparison also holds for any continuation, including on a miss.
-/

namespace GMP.Adaptive.Trace

open Execution Compact

/-- A loop round tests the index, divides by four, binds the quotient
and increments the index. -/
def rounds : ℕ → List Event
  | 0 => []
  | i+1 => .guard :: .arithmetic :: .assign :: .arithmetic :: rounds i

/-- Once for the input volume and once for the excess label count. -/
def measurement : List Event :=
  [.load,.assign,.arithmetic,.assign,.arithmetic,.assign]

def check (d : ℕ) : List Event :=
  measurement ++ measurement ++ rounds d ++ [.guard,.assign,.compare]

def added (d : ℕ) : List Event := check d ++ [.assign,.guard]

theorem length (d : ℕ) : (added d).length = 4*d+17 := by
  have total : (rounds d).length = 4*d := by
    induction d with
    | zero => rfl
    | succ i ih =>
      simp only [rounds,List.length_cons,ih]
      omega
  simp only [added,check,measurement,List.length_append,List.length_cons,List.length_nil,total]
  omega

private theorem divisions (n i d s : ℕ) :
    (repeatFrom shrink.eval n i (d,s)).2 = rounds n ++ [.guard] := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    change .guard :: .arithmetic :: .assign :: .arithmetic ::
      (repeatFrom shrink.eval n (i+1) (d,s/4)).2 = _
    rw [ih]
    rfl

private theorem positive_log (d s : ℕ) :
    (positive.eval (d,s)).2 = rounds d ++ [.guard,.assign,.compare] := by
  change (repeatFrom shrink.eval d 0 (d,s)).2 ++ [.assign,.compare] = _
  rw [divisions,List.append_assoc]
  rfl

private theorem raw (L : ℕ) (u : Context) :
    ((test L).eval u).2 = measurement ++ measurement ++
      (positive.eval (((difference L).eval u).1,(volume.eval u).1)).2 := rfl

/-- The same payload and the exact same suffix remain after a single
contiguous block is inserted into the second log. -/
structure Insertion {X : Type} (pre block : List Event) (a b : Log X) : Prop where
  same : a.1 = b.1
  suffix : ∃ tail, a.2 = pre ++ block ++ tail ∧ b.2 = pre ++ tail

theorem Insertion.resume {pre block : List Event} {a b : Log Compact.Result}
    (h : Insertion pre block a b) (p : GraphicCode) :
    Insertion pre block (Compact.resume back p a) (Compact.resume back p b) := by
  rcases a with ⟨v,xs⟩
  rcases b with ⟨w,ys⟩
  obtain ⟨same,tail,left,right⟩ := h
  change v = w at same
  subst w
  change xs = _ at left
  change ys = _ at right
  rcases v with bits | ⟨ids,y⟩
  · exact ⟨rfl,tail,left,right⟩
  refine ⟨rfl,tail ++ (join (p.eval y) (back ids)).2,?_,?_⟩
  all_goals simp only [Compact.resume,delay,left,right,List.append_assoc]

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

def before := (pack.eval (GMP.encode G)).2 ++ [.assign]

private theorem check_log :
    ((test L).eval (saved G)).2 = check (G.retained.card-L) := by
  have size : ((difference L).eval (saved G)).1 = G.retained.card-L :=
    congrArg Prod.fst (count G L)
  rw [raw,size,positive_log,check,List.append_assoc]
  simp only [List.append_assoc]

private theorem branch_log :
    (dispatch L ((test L).eval (saved G)).1).2 =
      .guard :: (inspect (Shortcut.tests (chosen L G)) (packed G)).2 := by
  have first : ((test L).eval (saved G)).1 = (packed G,allowed G L) :=
    congrArg Prod.fst (test_run G L)
  rw [first,dispatch,chosen]
  cases accepted : allowed G L
  · rfl
  simp only [pureVal,choose,ite_true,all_eq,List.nil_append]

/-- This is the chronological event list printed by the two CLI modes
when the fixed program is given the chosen cutoff. -/
theorem probe_splice :
    Insertion (before G) (added (G.retained.card-L)) (probe L (GMP.encode G))
      (Compact.probe (chosen L G) (GMP.encode G)) := by
  refine ⟨(compare_probe L G).same,
    (inspect (Shortcut.tests (chosen L G)) (packed G)).2,?_,?_⟩
  · change (pack.eval (GMP.encode G)).2 ++ .assign ::
      (join ((test L).eval (saved G)) (dispatch L)).2 = _
    simp only [join,check_log,branch_log,before,added,List.append_assoc,
      List.cons_append,List.nil_append]
  simp only [Compact.probe,before,join,inspect,packed,List.append_assoc,
    List.cons_append,List.nil_append]

theorem execution_splice (p : GraphicCode) :
    Insertion (before G) (added (G.retained.card-L))
      ((algorithm L p).eval (GMP.encode G))
      ((Compact.algorithm (chosen L G) p).eval (GMP.encode G)) := by
  rw [execution,Compact.execution]
  exact (probe_splice L G).resume p

end GMP.Adaptive.Trace

