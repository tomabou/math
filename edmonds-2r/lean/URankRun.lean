import UCore

/-! # Tail-recursive execution of large rank computations

The recursive semantics in UCore are convenient for induction. During
execution the accumulator below also records the cost, height and
safety of the prefix already processed. The result, including the
entire final tape, agrees with the original semantics.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform.Job
variable {α F : Type} [Field F] [Height F] [DecidableEq F]

private def runAcc : Job α → Tape F → ℕ → ℕ → Prop → Outcome F α
  | .ret a, s, c, h, ok => ⟨s,a,c,h,ok⟩
  | .gate op a b k, s, c, h, ok =>
    let x := s.read a
    let y := s.read b
    let z := op.eval x y
    runAcc (k s.next) (s.push z) (c+6) (max h (ht z))
      (ok ∧ s.valid a ∧ s.valid b ∧ (op = .div → y ≠ 0))
  | .test a k, s, c, h, ok =>
    runAcc (k (decide (s.read a = 0))) s (c+4) h (ok ∧ s.valid a)
  | .advance k, s, c, h, ok => runAcc (k ()) s (c+4) h ok

/-- Run the address program with tail calls at each instruction. -/
def runTail (p : Job α) (s : Tape F) : Outcome F α := p.runAcc s 0 0 True

private theorem runAcc_eq (p : Job α) (s : Tape F) (c h : ℕ) (ok : Prop) :
    p.runAcc s c h ok = (p.run s).before c h ok := by
  induction p generalizing s c h ok with
  | ret => simp [runAcc,run,Outcome.before]
  | gate _ _ _ _ ih | test _ _ ih | advance _ ih =>
    simp [runAcc,run,ih,Outcome.before,Nat.add_assoc,max_assoc,and_assoc]

/-- Every specification proved for run transfers to runTail. -/
theorem runTail_eq (p : Job α) (s : Tape F) : p.runTail s = p.run s := by
  simp [runTail,runAcc_eq,Outcome.before]

end SymbolicRank.Uniform.Job
