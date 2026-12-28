import GMP.Time.Search.DeskFlags

/-!
# Local update routines selected by the search driver
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

def day (z : Direct) := calendar z.1
def newHigh (z : Direct) := fresh (z.1,z.2.1)
def due (z : Direct) := signal (z.1.1.1,z.1.2.2.2,z.2)
def repeatEdge (z : Direct) := replay (z.1.1.1,z.1.2.2.2,z.2)
def enable (u : Bool) (z : Direct) := wake (z.1.1.1,z.1.2.2.2,u,z.2.1)

theorem day_checked : Checked Bit day := by certify_cost [calendar_checked]
theorem newHigh_checked : Checked Bit newHigh := by certify_cost [fresh_checked]
theorem due_expr : Expr Bit due := by certify_cost [signal_expr]
theorem repeatEdge_expr : Expr Bit repeatEdge := by certify_cost [replay_expr]
theorem enable_expr (u : Bool) : Expr Bit (enable u) := by
  unfold enable; certify_cost [wake_expr]

abbrev Job (Y : Type) := Routine Bit Command (Ticket Y)

def settleJob : Job Events := ⟨applyAt day,applyAt_checked day day_checked⟩
def highJob : Job Events := ⟨applyAt newHigh,applyAt_checked newHigh newHigh_checked⟩
def dueJob : Job Bool := ⟨applyScalar due,applyScalar_checked due due_expr⟩
def repeatJob : Job Bool := ⟨applyScalar repeatEdge,applyScalar_checked repeatEdge repeatEdge_expr⟩
def activateJob (u : Bool) : Job Bool :=
  ⟨applyScalar (enable u),applyScalar_checked (enable u) (enable_expr u)⟩

variable {p : Panel} {d : Data} {v : Bool} {n i j c : ℕ} {f : Face} {l : Events}

theorem settleJob_eq (h : calendar (p,v,n,face d v) = ((p,f,l),c)) :
    settleJob.run (p,d,v,n,i,j) = ((p,save d v f,l),c+5) :=
  applyAt_eq (op:=day) (z:=(p,d,v,n,i,j)) h

theorem highJob_eq (h : fresh ((p,v,n,face d v),i) = ((p,f,l),c)) :
    highJob.run (p,d,v,n,i,j) = ((p,save d v f,l),c+5) :=
  applyAt_eq (op:=newHigh) (z:=(p,d,v,n,i,j)) h

theorem dueJob_eq :
    dueJob.run (p,d,v,n,i,j) = ((p,save d v (signal (p.1,face d v,i,j)).1,true),19) :=
  applyScalar_eq due (p,d,v,n,i,j)

theorem repeatJob_eq :
    repeatJob.run (p,d,v,n,i,j) = ((p,save d v (replay (p.1,face d v,i,j)).1,true),47) :=
  applyScalar_eq repeatEdge (p,d,v,n,i,j)

theorem activateJob_eq (u : Bool) :
    (activateJob u).run (p,d,v,n,i,j) =
      ((p,save d v (wake (p.1,face d v,u,i)).1,true),20) := by
  have q := applyScalar_eq (enable u) (p,d,v,n,i,j)
  simp only [enable,wake_cost] at q
  exact q

end GMP.Search.Desk

