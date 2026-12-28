import GMP.Time.Search.StackLoop

/-!
# Exact cost of the two-loop implementation

The recursion below is a denotation for reasoning. Only run, whose
judgment uses primitive loop, read and write, is called by programs.
-/

namespace GMP.Search.StackLoop

open GMP.Cost

variable {A X Y : Type}
    (down : X → Run (A × X)) (leaf : X → Run Y) (up : A × Y → Run Y) (blank : A)

def denote : ℕ → X → Run Y
  | 0,x => leaf x
  | n+1,x =>
    Cost.bind (down x) fun d =>
    Cost.bind (denote n d.2) fun y => up (d.1,y)

theorem kept (n : ℕ) (x : State A X) :
    (Cost.loop n (fun _ => push down) x).1.1.1.1 = x.1.1.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [loop_head]
    exact (ih (push down x).1).trans rfl

theorem core_eq (x : State A X) :
    core down leaf up blank x = stage down leaf up blank x.1.1.1 x := by
  simp only [core,stage,Cost.bind,Cost.frame,kept]

theorem stage_eq (n h i : ℕ) (a : Array A) (enough : i+n ≤ a.size) (x : X) :
    let v := denote down leaf up n x
    ∃ b : Array A, (∀ j < i, b[j]? = a[j]?) ∧
      stage down leaf up blank n (((h,i),a),x) = ((((h,i),b),v.1),v.2+4+11*n) := by
  induction n generalizing i a x with
  | zero =>
    refine ⟨a,fun _ _ => rfl,?_⟩
    rw [stage_zero]
    rfl
  | succ n ih =>
    let z := a.setIfInBounds i (down x).1.1
    have hi : i < a.size := by omega
    have room : i+1+n ≤ z.size := by simp only [z,Array.size_setIfInBounds]; omega
    obtain ⟨b,front,step⟩ := ih (i+1) z room (down x).1.2
    have frame : b[i]? = some (down x).1.1 := by
      rw [front i (Nat.lt_succ_self _)]
      simp [z,hi]
    refine ⟨b,?_,?_⟩
    · intro j lt
      rw [front j (by omega)]
      simp [z,lt.ne']
    dsimp only [z] at step
    simp only [stage_succ,push_eq,step,pop_eq up blank _ _ _ _ _ frame,
      denote,Cost.bind,Prod.mk.injEq,true_and]
    omega

theorem run_eq (n : ℕ) (x : X) :
    let z := denote down leaf up n x
    run down leaf up blank (n,x) = (z.1,z.2+7+14*n) := by
  obtain ⟨_,_,eq⟩ := stage_eq down leaf up blank n n 0 (Array.replicate n blank) (by simp) x
  simp only [run,Cost.bind,Cost.extend,Cost.alloc,core_eq,eq,ret,Prod.mk.injEq,true_and]
  omega

end GMP.Search.StackLoop

