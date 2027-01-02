import NR15.Root.Nest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Nest
open NR53 NR15.Run Finset NR15.Root.Index

variable {F X Y : Type} [Field F] [DecidableEq F]

variable {P : Processor F X Y} {x w z u : X} {y : Y} {n m d : ℕ} {s : Mem X}

theorem advance_ok (a : P.done x = false) (r : P.recurse x = false)
    (e : P.direct.Runs x w n) (d : ℕ) (s : Mem X) :
    Job.Path P.machine P.test (x,d,s) (w,d,s) n 1 := by
  apply Job.Path.single (by simp [Processor.test,a])
  refine Job.branch_false (x:=(x,d,s)) a ?_
  refine Job.branch_false r ?_
  exact ⟨((x,d,s),w),⟨rfl,e⟩,⟨rfl,P.direct.pos e⟩⟩

theorem push_ok (a : P.done x = false) (r : P.recurse x = true)
    (e : P.fork.Runs x (z,w) n) (d : ℕ) (s : Mem X) :
    Job.Path P.machine P.test (x,d,s) (w,d+1,store s d z) n 1 := by
  apply Job.Path.single (by simp [Processor.test,a])
  refine Job.branch_false (x:=(x,d,s)) a ?_
  refine Job.branch_true r ?_
  exact ⟨((x,d,s),z,w),⟨rfl,e⟩,⟨rfl,P.fork.pos e⟩⟩

theorem pop_ok (a : P.done x = true) (b : P.answer.Runs x y m)
    (c : P.pop.Runs (z,y) w n) (e : s d = z) :
    Job.Path P.machine P.test (x,d+1,s) (w,d,s) (m+n) 1 := by
  apply Job.Path.single (by simp [Processor.test])
  refine Job.branch_true (x:=(x,d+1,s)) a ?_
  refine ⟨((x,d+1,s),y),⟨rfl,P.answer.mono b (by omega)⟩,(((x,d+1,s),y),w),
    ⟨rfl,?_⟩,⟨rfl,by have t := P.pop.pos c; omega⟩⟩
  change P.pop.Runs (s d,y) w (m+n)
  rw [e]
  exact P.pop.mono c (by omega)

theorem path_steps {k : ℕ} {x y : State X}
    (u : Job.Path P.machine P.test x y n k) : k ≤ n := by
  induction u with
  | nil => exact le_rfl
  | more _ e _ ih => have a := P.machine.pos e; omega

end NR15.Root.Nest
