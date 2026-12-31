import Rank2.CheckRank.StrategyTrial
import Rank2.CheckRank.StrategyShape
import Rank2.CheckRank.StrategyCount

/-!
# Enumerating a single instruction

The continuations `later`, `next` and `arith` are called on the new
frames only after operand and depth checks. A split is joined by
`combine`, so the program never enumerates pairs of continuations.
-/
set_option autoImplicit false
namespace Rank2.Synth.Strategy

open Audit TreeList Trial

variable {d w u : ℕ} (j : Job) (s : Frame d)

def exits : Trial (Plan j d) :=
  pick (reports j.n j.p j.m) fun y => test (judge (clause j s (.ret y))) (.ret y)

def byLiteral (next : Frame (d+1) → Trial (Plan j (d+1))) : Trial (Plan j d) :=
  pick TreeList.bits fun c => (next (j.push s (symLit c))).map (Tree.literal c)

def byArithmetic (w : ℕ) (arith : Arith → Frame (d+1) → Trial (Plan j (d+1))) :
    Trial (Plan j d) :=
  pick (operators (w+1)) fun o => pick (List.finRange d) fun i =>
    pick (List.finRange d) fun k =>
      (arith o (j.push s (symOp o (s.regs i) (s.regs k)))).map (Tree.binary o i k)

def bySplit (later : Frame d → Trial (Plan j d)) : Trial (Plan j d) :=
  pick (List.finRange d) fun i =>
    (later (s.branch i true)).combine (fun _ => later (s.branch i false)) (Tree.split i)

def step (w : ℕ) (next : Frame (d+1) → Trial (Plan j (d+1)))
    (arith : Arith → Frame (d+1) → Trial (Plan j (d+1)))
    (later : Frame d → Trial (Plan j d)) : Trial (Plan j d) :=
  (exits j s).fallback fun _ =>
    (byLiteral j s next).fallback fun _ =>
      (byArithmetic j s w arith).fallback fun _ => bySplit j s later

variable {next : Frame (d+1) → Trial (Plan j (d+1))}
    {arith : Arith → Frame (d+1) → Trial (Plan j (d+1))}
    {later : Frame d → Trial (Plan j d)}

theorem exits_ok : (exits j s).Solves (Exit j s) (labels j) := by
  have h (y : Report j.n j.p j.m) := Solves.test (judge (clause j s (.ret y))) (Tree.ret
    (B:=Addr (Report j.n j.p j.m)) (n:=d) y)
  apply (Solves.pick (reports j.n j.p j.m) h).change
  · intro t
    simp [Exit,judge_iff,Works]
  simp [reports_count]

theorem byLiteral_ok (h : ∀ a, (next a).Solves (Admits j a w) u) :
    (byLiteral j s next).Solves (Literal j s w) (2*u) := by
  have hc (c : Bool) := (h (j.push s (symLit c))).map (Tree.literal c)
  apply (Solves.pick TreeList.bits hc).change
  · intro t
    simp [Literal]
  exact le_rfl

theorem byArithmetic_ok (h : ∀ o : Arith, ∀ a, (arith o a).Solves (Admits j a (w+1-o.cost)) u) :
    (byArithmetic j s w arith).Solves (Arithmetic j s w) (4*(d*(d*u))) := by
  have hk (o : Arith) (i k : Fin d) :=
    (h o (j.push s (symOp o (s.regs i) (s.regs k)))).map (Tree.binary o i k)
  have hi (o : Arith) (i : Fin d) := Solves.pick (List.finRange d) (hk o i)
  have ho (o : Arith) := Solves.pick (List.finRange d) (hi o)
  apply (Solves.pick (operators (w+1)) ho).change
  · intro t
    simp [Arithmetic]
  simp only [List.length_finRange]
  exact Nat.mul_le_mul_right _ (op_count _)

theorem bySplit_ok (h : ∀ a, (later a).Solves (Admits j a w) u) :
    (bySplit j s later).Solves (Branch j s w) (d*(u+u)) := by
  have hi (i : Fin d) :=
    (h (s.branch i true)).combine (h (s.branch i false)) (Tree.split i)
  apply (Solves.pick (List.finRange d) hi).change
  · intro t
    simp [Branch]
  simp

theorem step_ok
    (hn : ∀ a, (next a).Solves (Admits j a w) (budget j w (d+1)))
    (ha : ∀ o : Arith, ∀ a, (arith o a).Solves (Admits j a (w+1-o.cost)) (budget j w (d+1)))
    (hl : ∀ a, (later a).Solves (Admits j a w) (budget j w (d+1))) :
    (step j s w next arith later).Solves (Admits j s (w+1)) (budget j (w+1) d) :=
  ((exits_ok j s).fallback ((byLiteral_ok j s hn).fallback
    ((byArithmetic_ok j s ha).fallback (bySplit_ok j s hl)))).change
      (shape_succ j s w) (budget_step j w d)


end Rank2.Synth.Strategy
