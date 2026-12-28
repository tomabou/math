import GMP.Bounded.Iteration

/-!
# A complete execution with validated addresses

Each leaf involving sparse storage must exhibit the value and events
of the checked implementation. Ordinary leaves use the same scalar
rules as before. The premises of a compound instruction determine
the value and event sequence passed to the next instruction.
-/

namespace GMP.Execution

open ScalarTrace Bounded

variable {F X Y : Type} [Field F] [DecidableEq F]

namespace ScalarTerm

def Safe {X Y : Type} : ScalarTerm F X Y → X → Physical.Run Y
  | .value _ v, x => Physical.only (pureVal (v.run x))
  | .idx f p q, x => Physical.only (f.run (p.run x) (q.run x))
  | .field f p q, x => Physical.only (f.run (p.run x) (q.run x))
  | .zero p, x => Physical.only (op .zeroTest (decide (p.run x = 0)))
  | .neg p, x => Physical.only (op .logic (!p.run x))
  | .conj p q, x => Physical.only (op .logic (p.run x && q.run x))
  | .disj p q, x => Physical.only (op .logic (p.run x || q.run x))
  | .read d p i v, x => Physical.only (d.access .load ((p.run x)[i.run x]?.getD (v.run x)))
  | .sparse, x => Bounded.read F x
  | .size p, x => Physical.only (op .load (p.run x).size)
  | .branch t p q, x => Physical.choose (t.Safe x) (p.Safe x) (q.Safe x)
  | .bind p q, x => Physical.join (p.Safe x) (fun y => q.Safe (x,y))
  | .input v t, x => t.Safe (v.run x)

theorem safe_run (t : ScalarTerm F X Y) (x : X) : Sim (t.Safe x) (t.eval x) := by
  induction t with
  | sparse => exact Sim.read F x
  | branch _ _ _ b p q => exact Sim.branch_rule (b x) (p x) (q x)
  | bind _ _ h k =>
    rw [Safe,eval]
    exact Sim.join_rule (h x) (fun y => k (x,y))
  | input v _ h => exact h (v.run x)
  | _ => exact Sim.same _

end ScalarTerm

namespace Code

def Safe {X Y : Type} : Code F X Y → X → Physical.Run Y
  | .value v, x => Physical.only (pureVal (v.run x))
  | .observe t, x => t.Safe x
  | .input v q, x => q.Safe (v.run x)
  | .output p v, x => Physical.post (p.Safe x) v.run
  | .frame p, x => Physical.carry p.Safe x
  | .branch b p q, x => Physical.choose (b.Safe x) (p.Safe x) (q.Safe x)
  | .bind t q, x => Physical.join (t.Safe x) (fun y => q.Safe (x,y))
  | .invoke _ v p q, x => Physical.join (p.Safe (v.run x)) (fun y => q.Safe (x,y))
  | .pipe p q, x => Physical.join (p.Safe x) q.Safe
  | .alloc d n v, x => Physical.only (fillCells d (v.run x) (n.run x))
  | .extend d n v, x => Physical.only (post (fillCells d (v.run x) (n.run x)) (Prod.mk x))
  | .update d a i v, x =>
    let z := a.run x
    Physical.only (post (ScalarTrace.set d z.2 (i.run x) (v.run x)) (Prod.mk z.1))
  | .store d a i v, x => Physical.only (ScalarTrace.set d (a.run x) (i.run x) (v.run x))
  | .reserve, x => Bounded.reserve F x
  | .sparseWrite, x => Bounded.write F x
  | .fresh _, x => Physical.only (Execution.fresh x)
  | .append d, x => Physical.only (ScalarTrace.extend d x)
  | .exchange d, x => Physical.only (ScalarTrace.replace d x)
  | .loop n p, x => Physical.repeatFrom p.Safe (n.run x) 0 x
  | .untilFlag n p, x => Physical.stopFrom p.Safe (n.run x) 0 x

theorem safe_run (p : Code F X Y) (x : X) : Sim (p.Safe x) (p.eval x) := by
  induction p with
  | observe t => exact t.safe_run x
  | input v _ h => exact h (v.run x)
  | output _ v h => exact Sim.post_rule (h x) v.run
  | frame _ h => exact Sim.carry_rule h x
  | branch t _ _ p q => exact Sim.branch_rule (t.safe_run x) (p x) (q x)
  | bind t _ q =>
    rw [Safe,eval]
    exact Sim.join_rule (t.safe_run x) (fun y => q (x,y))
  | invoke _ v _ _ p q =>
    rw [Safe,eval]
    exact Sim.join_rule (p (v.run x)) (fun y => q (x,y))
  | pipe _ _ p q => exact Sim.join_rule (p x) q
  | reserve => exact Sim.reserve F x
  | sparseWrite => exact Sim.write F x
  | loop n _ h => exact Sim.repeat_rule h (n.run x) 0 x
  | untilFlag n _ h => exact Sim.stop_rule h (n.run x) 0 x
  | _ => exact Sim.same _

theorem safe_unique (p : Code F X Y) (x : X) : ∃! z, p.Safe x z := by
  obtain ⟨e,h,_⟩ := p.safe_run x
  rw [h]
  exact ⟨_,rfl,fun _ g => Eq.symm g⟩

/-- The same value with only the specified local replacements. -/
theorem safe_result {p : Code F X Y} {x : X} {z : Log Y} (run : p.Safe x z) :
    z.1 = (p.eval x).1 ∧ Blocks (p.eval x).2 z.2 := by
  obtain ⟨e,h,o⟩ := p.safe_run x
  rw [h] at run
  change ((p.eval x).1,e) = z at run
  subst z
  exact ⟨rfl,o⟩

end Code

end GMP.Execution
