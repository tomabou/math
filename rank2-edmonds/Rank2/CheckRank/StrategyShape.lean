import Rank2.CheckRank.StrategyPath

/-! Decomposing a feasible solution by its first instruction. -/
set_option autoImplicit false
namespace Rank2.Synth.Strategy

open Audit

variable {d : ℕ} (j : Job) (s : Frame d)

def Admits (w : ℕ) (t : Plan j d) : Prop := t.depth ≤ w ∧ Works j s t

def Exit (t : Plan j d) : Prop :=
  ∃ y : Report j.n j.p j.m, Works j s (.ret y) ∧ Tree.ret y = t

def Literal (w : ℕ) (t : Plan j d) : Prop :=
  ∃ (c : Bool) (q : Plan j (d+1)), Admits j (j.push s (symLit c)) w q ∧ Tree.literal c q = t

def Arithmetic (w : ℕ) (t : Plan j d) : Prop :=
  ∃ o : Arith, o.cost ≤ w+1 ∧ ∃ (i k : Fin d) (q : Plan j (d+1)),
    Admits j (j.push s (symOp o (s.regs i) (s.regs k))) (w+1-o.cost) q ∧ Tree.binary o i k q = t

def Branch (w : ℕ) (t : Plan j d) : Prop :=
  ∃ (i : Fin d) (q r : Plan j d), Admits j (s.branch i true) w q ∧
    Admits j (s.branch i false) w r ∧ Tree.split i q r = t

theorem shape_zero (t : Plan j d) : Exit j s t ↔ Admits j s 0 t := by
  cases t with
  | binary o i k q =>
    have h := TreeList.positive o
    simp [Exit,Admits,Tree.depth,show o.cost ≠ 0 by omega]
  | _ => simp [Exit,Admits,Tree.depth]

theorem shape_succ (w : ℕ) (t : Plan j d) :
    Exit j s t ∨ Literal j s w t ∨ Arithmetic j s w t ∨ Branch j s w t ↔ Admits j s (w+1) t := by
  cases t <;> simp [Exit,Literal,Arithmetic,Branch,Admits,Tree.depth,works_literal,works_binary,
    works_split,show ∀ x : ℕ, 1+x ≤ w+1 ↔ x ≤ w from by intro x; omega]
  all_goals first | omega | grind


end Rank2.Synth.Strategy
