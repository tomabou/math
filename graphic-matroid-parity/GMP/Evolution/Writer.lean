import GMP.Inspect.Lift
import GMP.Queries.Tracks.Commit
import GMP.Queries.Posts.Record

/-!
# Writing an update without changing the scheduler's own clock

The tour advances on the last call. Its new snapshot and the list
of edits are installed before advancing the geometric index.
-/

namespace GMP.Records

open GMP.Cost GMP.Panels GMP.Queries

variable {E : Type} {i j n m ℓ t : ℕ} {q : E} {T : Tables}
  {ids : Array ℕ} {D : Tour.History.Data} {d : Dispatch.Advance}

abbrev Editor (E : Type) := Posts.Local E Dispatch.Advance (Bool × Array ℕ)

variable (send : Editor E)

def update (z : Desk E × Dispatch.Advance) : Run (Desk E × Bool) :=
  Cost.bind (frame send.run ((z.1.1,z.1.2.1.2.2,z.1.2.2),z.1.2.1.2.1,z.2)) fun u =>
    branch (ret u.2.2.1)
      (fun _ =>
        let q := frame Tracks.commit ((u.1.1,u.2.1,u.1.2.1),u.1.2.2,u.2.2.2)
        (((q.1.1.1,(q.1.2.1,q.1.1.2),q.1.2.2),true),q.2))
      (fun _ => ret ((u.1.1,(u.2.2.2,u.2.1,u.1.2.1),u.1.2.2),false))

def writer : Posts.Writer (Desk E) :=
  ⟨update send,by unfold update; certify_cost [send.checked,Tracks.commit_checked]⟩

theorem writer_wait (no : (send.run (q,d)).1.2.1 = false) (n m ℓ t : ℕ) (ids : Array ℕ)
    (T : Tables) (D : Tour.History.Data) :
    let out := send.run (q,d)
    (writer send).run (Tracks.status n m ℓ t (q,T) ids D,d) =
      ((Tracks.status n m ℓ t (out.1.1,T) out.1.2.2 D,false),out.2+2) := by
  simp only [writer,update,Tracks.status,Tracks.atDate,Cost.bind,branch,frame,ret,no,
    Bool.false_eq_true,ite_false]

theorem writer_finish (yes : (send.run (q,d)).1.2.1 = true) (n m ℓ t : ℕ) (ids : Array ℕ)
    (T : Tables) (D : Tour.History.Data) :
    let out := send.run (q,d)
    let commit := Tracks.commit (D,out.1.2.2)
    (writer send).run (Tracks.status n m ℓ t (q,T) ids D,d) =
      ((Tracks.status n m ℓ t (out.1.1,T) commit.1.1 commit.1.2,true),out.2+(commit.2+1)+1) := by
  simp only [writer,update,Tracks.status,Tracks.atDate,Cost.bind,branch,frame,ret,yes,ite_true,
    Nat.zero_add]

end GMP.Records
