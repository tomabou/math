import GMP.Execution.Memory

/-!
# A second semantics, with sparse calls governed by their implementations

An execution relates an input to an answer and an ordered list of
individual operations. At each sparse call the rules require the
result and events of ordinary scalar code on every representation.
The dense rules are the original scalar access rules. The relational
sequencing rules pass the actual intermediate answer to the next step.
The two semantics agree on the entire pair, for every finite program.
-/

namespace GMP.Execution

open ScalarTrace

variable {F X Y : Type} [Field F] [DecidableEq F]

namespace ScalarTerm

def Executes {X Y : Type} : ScalarTerm F X Y → X → Physical.Run Y
  | .value _ v, x => Physical.only (pureVal (v.run x))
  | .idx f p q, x => Physical.only (f.run (p.run x) (q.run x))
  | .field f p q, x => Physical.only (f.run (p.run x) (q.run x))
  | .zero p, x => Physical.only (op .zeroTest (decide (p.run x = 0)))
  | .neg p, x => Physical.only (op .logic (!p.run x))
  | .conj p q, x => Physical.only (op .logic (p.run x && q.run x))
  | .disj p q, x => Physical.only (op .logic (p.run x || q.run x))
  | .read d p i v, x => Physical.only (d.access .load ((p.run x)[i.run x]?.getD (v.run x)))
  | .sparse, x => Physical.read F x
  | .size p, x => Physical.only (op .load (p.run x).size)
  | .branch t p q, x => Physical.choose (t.Executes x) (p.Executes x) (q.Executes x)
  | .bind p q, x => Physical.join (p.Executes x) (fun y => q.Executes (x,y))
  | .input v t, x => t.Executes (v.run x)

theorem executes_eq (t : ScalarTerm F X Y) (x : X) :
    t.Executes x = Physical.only (t.eval x) := by
  induction t with
  | sparse => exact Physical.read_only F x
  | branch _ _ _ b p q =>
    simp only [Executes,eval,b,p,q,Physical.choose_only]
  | bind _ _ p q => simp only [Executes,eval,p,q,Physical.join_only]
  | input v _ h => exact h (v.run x)
  | _ => rfl

end ScalarTerm

namespace Code

def Executes {X Y : Type} : Code F X Y → X → Physical.Run Y
  | .value v, x => Physical.only (pureVal (v.run x))
  | .observe t, x => t.Executes x
  | .input v q, x => q.Executes (v.run x)
  | .output p v, x => Physical.post (p.Executes x) v.run
  | .frame p, x => Physical.carry p.Executes x
  | .branch b p q, x => Physical.choose (b.Executes x) (p.Executes x) (q.Executes x)
  | .bind t q, x => Physical.join (t.Executes x) (fun y => q.Executes (x,y))
  | .invoke _ v p q, x => Physical.join (p.Executes (v.run x)) (fun y => q.Executes (x,y))
  | .pipe p q, x => Physical.join (p.Executes x) q.Executes
  | .alloc d n v, x => Physical.only (fillCells d (v.run x) (n.run x))
  | .extend d n v, x => Physical.only (post (fillCells d (v.run x) (n.run x)) (Prod.mk x))
  | .update d a i v, x =>
    let z := a.run x
    Physical.only (post (ScalarTrace.set d z.2 (i.run x) (v.run x)) (Prod.mk z.1))
  | .store d a i v, x => Physical.only (ScalarTrace.set d (a.run x) (i.run x) (v.run x))
  | .reserve, x => Physical.reserve F x
  | .sparseWrite, x => Physical.write F x
  | .fresh _, x => Physical.only (Execution.fresh x)
  | .append d, x => Physical.only (ScalarTrace.extend d x)
  | .exchange d, x => Physical.only (ScalarTrace.replace d x)
  | .loop n p, x => Physical.repeatFrom p.Executes (n.run x) 0 x
  | .untilFlag n p, x => Physical.stopFrom p.Executes (n.run x) 0 x

theorem executes_eq (p : Code F X Y) (x : X) :
    p.Executes x = Physical.only (p.eval x) := by
  induction p with
  | observe t => exact t.executes_eq x
  | input v _ h => exact h (v.run x)
  | output _ v h => simp only [Executes,eval,h,Physical.post_only]
  | frame _ h => rw [Executes,eval,funext h,Physical.carry_only]
  | branch _ _ _ p q =>
    simp only [Executes,eval,ScalarTerm.executes_eq,p,q,Physical.choose_only]
  | bind _ _ q =>
    simp only [Executes,eval,ScalarTerm.executes_eq,q,Physical.join_only]
  | invoke _ _ _ _ p q => simp only [Executes,eval,p,q,Physical.join_only]
  | pipe _ _ p q => rw [Executes,eval,p,funext q,Physical.join_only]
  | reserve => exact Physical.reserve_only F x
  | sparseWrite => exact Physical.write_only F x
  | loop _ _ h => rw [Executes,eval,funext h,Physical.repeatFrom_only]
  | untilFlag _ _ h => rw [Executes,eval,funext h,Physical.stopFrom_only]
  | _ => rfl

/-- The relation determines the very same output and every event in order. -/
theorem executes_iff (p : Code F X Y) (x : X) (z : Log Y) :
    p.Executes x z ↔ p.eval x = z := by
  rw [p.executes_eq]
  rfl

theorem terminates (p : Code F X Y) (x : X) :
    ∃! z : Log Y, p.Executes x z :=
  ⟨p.eval x,(p.executes_iff x _).mpr rfl,fun z h => ((p.executes_iff x z).mp h).symm⟩

end Code
end GMP.Execution

