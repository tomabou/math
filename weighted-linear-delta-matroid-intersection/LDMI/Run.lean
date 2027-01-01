import LDMI.Count
import LDMI.Interpreter

/-! A trace-free evaluator. Its result is determined by the big-step
execution, including the exact length of its event list. -/
namespace LDMI.Code
variable {K W A B : Type} {o : Ops K W} {f : A → B}

/-- Run the algorithm with two scalar observations. -/
def run {A B : Type} {f : A → B} (p : Code o f) (x : A) : Counted B :=
  match p with
  | .atom a => (a.fire x).count
  | .reciprocal => (guarded o x).count
  | .pair u v =>
    let a := u.run x
    let b := v.run x
    ⟨(a.value,b.value),a.time+b.time+2,a.peak+b.peak+2⟩
  | .seq u v =>
    let a := u.run x
    let b := v.run a.value
    ⟨b.value,a.time+1+b.time,a.peak+b.peak+2⟩
  | .cond c u v =>
    let a := c.run x
    let b := if a.value then u.run x else v.run x
    ⟨b.value,a.time+1+b.time,a.peak+3+b.peak⟩
  | .casesOpt c u v =>
    let a := c.run x
    let b := match a.value with | none => u.run x | some i => v.run (x,i)
    ⟨b.value,a.time+2+b.time,a.peak+3+b.peak⟩
  | .casesSum c u v =>
    let a := c.run x
    let b := match a.value with | .inl i => u.run (x,i) | .inr j => v.run (x,j)
    ⟨b.value,a.time+2+b.time,a.peak+3+b.peak⟩
  | .tab _ k u => Counted.table k fun i => u.run (x,i)
  | .scan _ k s u v => Counted.scan k s (u.run x) (fun a i => v.run (x,a,i))

theorem run_eq {p : Code o f} {x : A} {r : Execution B} (h : p.Exec x r) :
    p.run x = r.count := by
  induction p with
  | atom a =>
    rw [Exec,Atom.fires_iff] at h
    subst r
    rfl
  | reciprocal => rw [Exec] at h; subst r; rfl
  | pair u v ih jh =>
    rw [Exec] at h
    obtain ⟨a,b,left,right,rfl⟩ := h
    simp only [run,ih left,jh right,Execution.count,Execution.pair,List.length_append,
      List.length_cons,List.length_nil]
  | seq u v ih jh =>
    rw [Exec] at h
    obtain ⟨a,b,left,right,rfl⟩ := h
    simp only [run,ih left,Execution.count,jh right,Execution.seq,List.length_append,List.length_cons]
    congr 1
    omega
  | cond c u v ih jh kh =>
    rw [Exec] at h
    obtain ⟨a,b,test,branch,rfl⟩ := h
    split at branch
    next e =>
      simp only [run,ih test,Execution.count,e,if_true,jh branch,Execution.branch,
        List.length_append,List.length_cons]
      congr 1
      omega
    next e =>
      simp only [run,ih test,Execution.count,e,Bool.false_eq_true,if_false,kh branch,Execution.branch,
        List.length_append,List.length_cons]
      congr 1
      omega
  | casesOpt c u v ih jh kh =>
    rw [Exec] at h
    obtain ⟨a,b,test,branch,rfl⟩ := h
    cases e : a.value with
    | none =>
      rw [e] at branch
      simp only [run,ih test,Execution.count,e,jh branch,Execution.casesTag,
        List.length_append,List.length_cons]
      congr 1
      omega
    | some i =>
      rw [e] at branch
      simp only [run,ih test,Execution.count,e,kh branch,Execution.casesTag,
        List.length_append,List.length_cons]
      congr 1
      omega
  | casesSum c u v ih jh kh =>
    rw [Exec] at h
    obtain ⟨a,b,test,branch,rfl⟩ := h
    cases e : a.value with
    | inl i =>
      rw [e] at branch
      simp only [run,ih test,Execution.count,e,jh branch,Execution.casesTag,
        List.length_append,List.length_cons]
      congr 1
      omega
    | inr j =>
      rw [e] at branch
      simp only [run,ih test,Execution.count,e,kh branch,Execution.casesTag,
        List.length_append,List.length_cons]
      congr 1
      omega
  | tab d k u ih =>
    rw [Exec.eq_def] at h
    obtain ⟨a,t,w,rfl⟩ := h
    exact Counted.table_count k (fun i t e => ih e) w
  | scan d k s u v ih jh =>
    rw [Exec.eq_def] at h
    obtain ⟨a,b,init,body,rfl⟩ := h
    rw [run,ih init]
    exact Counted.scan_count k s (fun z i t e => jh e) body

end LDMI.Code
