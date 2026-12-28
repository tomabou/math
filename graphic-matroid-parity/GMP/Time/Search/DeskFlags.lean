import GMP.Time.Search.DeskFresh

/-!
# The two orientations share their fixed adjacency and order matrices
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

def focus (z : Bool × Stack) :=
  branch (ret z.1) (fun _ => ret (z.2.2,z.2.1)) (fun _ => ret z.2)

def face (d : Data) (u : Bool) : Face := (focus (u,d.1)).1.1
def save (d : Data) (u : Bool) (f : Face) : Data :=
  ((focus (u,f,(focus (u,d.1)).1.2)).1,d.2)

theorem focus_expr : Expr Bit focus := by certify_cost
theorem focus_cost (z : Bool × Stack) : (focus z).2 = 1 := by rcases z with ⟨u,d⟩; cases u <;> rfl

theorem face_save (d : Data) (u : Bool) (f : Face) : face (save d u f) u = f := by
  cases u <;> rfl
theorem face_other (d : Data) (u : Bool) (f : Face) : face (save d u f) (!u) = face d (!u) := by
  cases u <;> rfl
theorem target_save (d : Data) (u : Bool) (f : Face) : (save d u f).2 = d.2 := rfl

abbrev Args := ℕ × ℕ × ℕ
abbrev Command := Panel × Data × Bool × Args
abbrev Direct := Query × ℕ × ℕ
abbrev Ticket (X : Type) := Panel × Data × X

def request (z : Command) : Direct :=
  ((z.1,z.2.2.1,z.2.2.2.1,face z.2.1 z.2.2.1),z.2.2.2.2)

def applyAt {X : Type} (op : Direct → Run (Result X)) (z : Command) : Run (Ticket X) :=
  let u := z.2.2.1
  let a := z.2.2.2
  Cost.bind (focus (u,z.2.1.1)) fun d =>
  Cost.bind (Cost.frame op ((u,d.2,z.2.1.2),(z.1,u,a.1,d.1),a.2)) fun w =>
  Cost.bind (focus (w.1.1,w.2.2.1,w.1.2.1)) fun r =>
  ret (w.2.1,(r,w.1.2.2),w.2.2.2)

def applyScalar (op : Direct → Run Face) (z : Command) : Run (Ticket Bool) :=
  let u := z.2.2.1
  let a := z.2.2.2
  Cost.bind (focus (u,z.2.1.1)) fun d =>
  Cost.bind (op ((z.1,u,a.1,d.1),a.2)) fun w =>
  Cost.bind (focus (u,w,d.2)) fun r =>
  ret (z.1,(r,z.2.1.2),true)

theorem applyAt_checked {X : Type} (op : Direct → Run (Result X)) (o : Checked Bit op) :
    Checked Bit (applyAt op) := by
  unfold applyAt
  certify_cost [focus_expr,o]

theorem applyScalar_checked (op : Direct → Run Face) (o : Expr Bit op) :
    Checked Bit (applyScalar op) := by
  unfold applyScalar
  certify_cost [focus_expr,o]

theorem applyAt_eq {X : Type} {op : Direct → Run (Result X)} {z : Command} {f : Face}
    {x : X} {c : ℕ} (h : op (request z) = ((z.1,f,x),c)) :
    applyAt op z = ((z.1,save z.2.1 z.2.2.1 f,x),c+5) := by
  unfold request face at h
  simp only [applyAt,Cost.bind,Cost.frame,focus_cost,h,save,ret]
  congr 1
  omega

theorem applyScalar_eq (op : Direct → Run Face) (z : Command) :
    applyScalar op z =
      ((z.1,save z.2.1 z.2.2.1 (op (request z)).1,true),(op (request z)).2+5) := by
  simp only [applyScalar,Cost.bind,focus_cost,save,request,face,ret]
  congr 1
  omega

end GMP.Search.Desk

