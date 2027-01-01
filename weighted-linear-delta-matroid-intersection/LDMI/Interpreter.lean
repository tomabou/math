import LDMI.LoopProof

/-! Structural interpretation of all well-formed programs. Execution
produces a finite report, together with a proof that it is the unique
report allowed by the evaluation rules. -/
namespace LDMI.Code
variable {K W A B : Type} {o : Ops K W} {f : A → B}

set_option maxHeartbeats 600000

/-- Construct a finite execution and verify its two resource bounds. -/
def finish {A B : Type} {f : A → B} (p : Code o f) (x : A) :
    Finished (p.Exec x) (f x) p.bound p.space :=
  match A, B, f, p with
  | _, _, _, .atom a => by
    have h := a.fire_spec x
    exact ⟨a.fire x,fun _ => by rw [Exec,Atom.fires_iff],h.1,h.2.1.le,h.2.2.le⟩
  | _, _, _, .reciprocal => by
    refine ⟨guarded o x,fun _ => by rw [Exec],?_,?_,?_⟩
    all_goals simp only [guarded,bound,space]; split <;> rfl
  | _, _, _, .pair u v => by
    let a := finish u x
    let b := finish v x
    refine ⟨a.out.pair b.out,?_,?_,?_,?_⟩
    · intro r; simp [Exec,a.exact_run,b.exact_run]
    · exact Prod.ext a.correct b.correct
    · have := a.time
      have := b.time
      simp only [bound,Execution.pair,List.length_append,List.length_cons,List.length_nil]
      omega
    · exact Nat.add_le_add_right (Nat.add_le_add a.space b.space) 2
  | _, _, _, @Code.seq _ _ _ _ _ _ _ g u v => by
    let a := finish u x
    let b := finish v a.out.value
    refine ⟨a.out.seq b.out,?_,?_,?_,?_⟩
    · intro r; simp [Exec,a.exact_run,b.exact_run]
    · exact b.correct.trans (congrArg g a.correct)
    · have := a.time
      have := b.time
      simp only [bound,Execution.seq,List.length_append,List.length_cons]
      omega
    · exact Nat.add_le_add_right (Nat.add_le_add a.space b.space) 2
  | _, _, _, .cond u v w => by
    let a := finish u x
    cases e : a.out.value with
    | true =>
      let b := finish v x
      refine ⟨a.out.branch b.out,?_,?_,?_,?_⟩
      · intro r; simp [Exec,a.exact_run,e,b.exact_run]
      · simpa only [a.correct.symm.trans e,if_true,Execution.branch] using b.correct
      · have := a.time
        have := b.time
        simp only [bound,Execution.branch,List.length_append,List.length_cons]
        omega
      · exact Nat.add_le_add (Nat.add_le_add_right a.space 3) (b.space.trans (le_max_left ..))
    | false =>
      let b := finish w x
      refine ⟨a.out.branch b.out,?_,?_,?_,?_⟩
      · intro r; simp [Exec,a.exact_run,e,b.exact_run]
      · simpa only [a.correct.symm.trans e,Bool.false_eq_true,if_false,Execution.branch] using b.correct
      · have := a.time
        have := b.time
        simp only [bound,Execution.branch,List.length_append,List.length_cons]
        omega
      · exact Nat.add_le_add (Nat.add_le_add_right a.space 3) (b.space.trans (le_max_right ..))
  | _, _, _, .casesOpt u v w => by
    let a := finish u x
    cases e : a.out.value with
    | none =>
      let b := finish v x
      refine ⟨a.out.casesTag b.out,?_,?_,?_,?_⟩
      · intro r; simp [Exec,a.exact_run,e,b.exact_run]
      · simpa only [a.correct.symm.trans e,Option.elim,Execution.casesTag] using b.correct
      · have := a.time
        have := b.time
        simp only [bound,Execution.casesTag,List.length_append,List.length_cons]
        omega
      · exact Nat.add_le_add (Nat.add_le_add_right a.space 3) (b.space.trans (le_max_left ..))
    | some i =>
      let b := finish w (x,i)
      refine ⟨a.out.casesTag b.out,?_,?_,?_,?_⟩
      · intro r; simp [Exec,a.exact_run,e,b.exact_run]
      · simpa only [a.correct.symm.trans e,Option.elim,Execution.casesTag] using b.correct
      · have := a.time
        have := b.time
        simp only [bound,Execution.casesTag,List.length_append,List.length_cons]
        omega
      · exact Nat.add_le_add (Nat.add_le_add_right a.space 3) (b.space.trans (le_max_right ..))
  | _, _, _, .casesSum u v w => by
    let a := finish u x
    cases e : a.out.value with
    | inl i =>
      let b := finish v (x,i)
      refine ⟨a.out.casesTag b.out,?_,?_,?_,?_⟩
      · intro r; simp [Exec,a.exact_run,e,b.exact_run]
      · simpa only [a.correct.symm.trans e,Sum.elim,Execution.casesTag] using b.correct
      · have := a.time
        have := b.time
        simp only [bound,Execution.casesTag,List.length_append,List.length_cons]
        omega
      · exact Nat.add_le_add (Nat.add_le_add_right a.space 3) (b.space.trans (le_max_left ..))
    | inr j =>
      let b := finish w (x,j)
      refine ⟨a.out.casesTag b.out,?_,?_,?_,?_⟩
      · intro r; simp [Exec,a.exact_run,e,b.exact_run]
      · simpa only [a.correct.symm.trans e,Sum.elim,Execution.casesTag] using b.correct
      · have := a.time
        have := b.time
        simp only [bound,Execution.casesTag,List.length_append,List.length_cons]
        omega
      · exact Nat.add_le_add (Nat.add_le_add_right a.space 3) (b.space.trans (le_max_right ..))
  | _, _, _, .tab _ k u => by exact Finished.table (fun i => finish u (x,i)) k
  | _, _, _, .scan _ k s u v => by exact Finished.loop (fun z i => finish v (x,z,i)) (finish u x) k s

def record (p : Code o f) (x : A) : Execution B := (p.finish x).out

theorem exec_iff (p : Code o f) (x : A) (r : Execution B) : p.Exec x r ↔ r = p.record x :=
  (p.finish x).exact_run r

theorem total (p : Code o f) (x : A) : ∃! r, p.Exec x r :=
  ⟨p.record x,(p.exec_iff x _).mpr rfl,fun _ h => (p.exec_iff x _).mp h⟩

theorem limits {p : Code o f} {x : A} {r : Execution B} (h : p.Exec x r) :
    r.value = f x ∧ r.trace.length ≤ p.bound ∧ r.peak ≤ p.space := by
  rw [(p.exec_iff x r).mp h]
  exact ⟨(p.finish x).correct,(p.finish x).time,(p.finish x).space⟩

end LDMI.Code
