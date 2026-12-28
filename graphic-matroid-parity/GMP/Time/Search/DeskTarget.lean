import GMP.Time.Search.DeskJobs

/-!
# Target registration and one Grow turn
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

def target (z : Command) : Run (Ticket Bool) :=
  Cost.bind (light (z.1.1,z.2.1.2,z.2.2.2.2.1)) fun r => ret (z.1,(z.2.1.1,r),true)

def expose (z : Command) : Run (Ticket (Array ℕ)) :=
  let t := z.1.1
  let u := z.2.2.1
  let x := z.2.2.2.2.1
  Cost.bind (flip (t,u,z.1.2.2.1)) fun r =>
  Cost.bind (Cost.frame Touch.run ((z.1.2,z.2.1.1),(t,r,x),z.2.1.2)) fun w =>
  ret ((w.2.1.1.1,w.1.1),(w.1.2,w.2.1.2),w.2.2)

theorem target_checked : Checked Bit target := by certify_cost [light_expr]
theorem expose_checked : Checked Bit expose := by certify_cost [flip_expr,Touch.run_checked]

def targetJob : Job Bool := ⟨target,target_checked⟩
def growJob : Job (Array ℕ) := ⟨expose,expose_checked⟩

variable {p : Panel} {b : System} {A : Pred} {d : Data} {v : Bool} {n i j c : ℕ}
    {f : Face} {l : Array ℕ}

def directedAt (b : System) := flipR b.up (relate edge b.n b.z)
def task (p : Panel) (u : Bool) (i : ℕ) : Touch.Control :=
  (p.1,(flip (p.1,u,p.2.2.1)).1,i)

theorem targetJob_spec (g : Ready b p) (h : Touch.Shows b.k d.2 A) (a : i < b.k) :
    ∃ w, targetJob.run (p,d,v,n,i,j) = ((p,(d.1,w),true),14) ∧
      Touch.Shows b.k w (openR A i) :=
  ⟨_,rfl,g.table.light h a⟩

theorem growJob_eq {w : ℕ}
    (h : Touch.run (task p v i,d.2) = (((task p v i,w),l),c)) :
    growJob.run (p,d,v,n,i,j) =
      ((p,(d.1,w),l),(flip (p.1,v,p.2.2.1)).2+(c+0+1)+1) := by
  unfold task at h
  simp only [growJob,expose,Cost.bind,Cost.frame,h,ret]

theorem growJob_spec (g : Ready b p) (h : Touch.Shows b.k d.2 A) (a : i < b.k) :
    ∃ w l B r, growJob.run (p,d,b.up,n,i,j) = ((p,(d.1,w),l),r) ∧
      Touch.Shows b.k w B ∧ Touch.Result b.k (directedAt b i) A l.toList B ∧
      r ≤ 18+62*(l.size+1) := by
  have q : Touch.available (task p b.up i) (directedAt b) i b.k :=
    ⟨g.table,g.table.flip g.entries.edges b.up,rfl,a⟩
  obtain ⟨w,l,B,r,t,u,v,z⟩ := Touch.run_spec q h
  refine ⟨w,l,B,_,growJob_eq t,u,v.result,?_⟩
  have := flip_cost (p.1,b.up,p.2.2.1)
  omega

end GMP.Search.Desk

