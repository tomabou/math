import GMP.Time.Search.Startup
import GMP.Time.Search.Seal

/-!
# Retaining the search state for a table call

The ordinary probe uses just the hit flag. A call for the shell
construction keeps the complete numerical core until it has generated
its two frozen forests. All scratch space belonging to the calendars
is released before that final sweep.
-/

namespace GMP.Search.Schedule.Plant

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change GMP.Outer

variable {Z X Y : Type} (P : Plant Z X Y) {n m : ℕ}

abbrev Output := Board × Core × HitMark ℕ
abbrev Record := Board × Frozen.Archive × HitMark ℕ
abbrev Pair := Board × Frozen.Archive × Frozen.Archive × HitMark ℕ

def checkpoint (z : ℕ × Board) : Run Output :=
  Cost.bind (Cost.size z.2.2) fun m =>
  Cost.bind (inputSizes (z.2.1.1,m)) fun d =>
  Cost.bind (Cost.frame P.init ((z.1,d),z.2)) fun i =>
  Cost.bind (Cost.frame P.visits.run (i.1.2.1,i.1.1,i.1.2.2,i.2)) fun j =>
  Cost.bind (canonical (j.1,j.2.2)) fun tag =>
  Cost.bind (Cost.frame P.release.run (tag,j.2.1)) fun u =>
  ret (u.2.1,u.2.2,u.1)

theorem checkpoint_checked : Checked Bit P.checkpoint := by
  certify_cost [P.legal.run,P.init_checked,P.release.checked,inputSizes_checked,canonical_checked]

def date (v : ℕ × Output) : Run Record :=
  Cost.bind (Cost.frame Core.snapshot ((v.2.1,v.2.2.2),v.1,v.2.2.1)) fun z =>
    ret (z.1.1,z.2,z.1.2)

theorem date_checked : Checked Bit date := by certify_cost [Core.snapshot_checked]

def record (z : ℕ × ℕ × Board) : Run Record :=
  Cost.bind (Cost.frame P.checkpoint z) date

theorem record_checked : Checked Bit P.record := by
  certify_cost [P.checkpoint_checked,date_checked]

def both (z : ℕ × Board) : Run Pair :=
  Cost.bind (Cost.add z.1 1) fun k =>
  Cost.bind (Cost.frame P.record ((z.1,k),z.1,z.1,z.2)) fun a =>
  Cost.bind (Cost.frame P.record (a.2.2.1,a.1.1,a.1.2,a.2.1)) fun b =>
  ret (b.2.1,b.1,b.2.2)

theorem both_checked : Checked Bit P.both := by
  certify_cost [P.record_checked]

def output (z : Marked (Station Z) ℕ) (n m : ℕ) : Output :=
  ((P.release.run z.1).1.1,(P.release.run z.1).1.2,endpoint (fun j => num (Names.decode n m j)) z.2)

theorem checkpoint_spec (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) :
    let z := P.init (board G s)
    let u := P.visits.run (k,dimensions G.matrix s,z.1)
    let v := P.release.run u.1.1
    let b := P.checkpoint (k,board G s)
    b.1 = P.output u.1 n m ∧ b.2 ≤ z.2 + u.2 + v.2 + 55 := by
  let z := P.init (board G s)
  let u := P.visits.run (k,dimensions G.matrix s,z.1)
  have dim := dimensions_eq G.matrix s
  have inp : inputSizes ((board G s).1.1,(board G s).2.size) =
      ((2*m+n,dimensions G.matrix s),8) := by
    rw [dim,board,GMP.size_mask]
    exact inputSizes_eq n m
  have id := canonical_spec n m u.1.2
  simp only [checkpoint,Cost.bind,Cost.size,Cost.frame,ret,inp,output]
  exact ⟨by rw [id.1],by
    have charge := id.2
    unfold u z at charge
    omega⟩

theorem record_eq (j k : ℕ) (b : Board) :
    let p := P.checkpoint (k,b)
    let r := Core.snapshot (j,p.1.2.1)
    P.record (j,k,b) = ((p.1.1,r.1,p.1.2.2),p.2+(r.2+1)+1) := by
  simp only [record,Cost.bind,Cost.frame,date,ret,Nat.add_zero]

theorem both_eq (j : ℕ) (b : Board) :
    let p := P.record (j,j,b)
    let r := P.record (j,j+1,p.1.1)
    P.both (j,b) = ((r.1.1,p.1.2.1,r.1.2),1+(p.2+(r.2+1)+1)+1) := by
  simp only [both,Cost.bind,Cost.add,Cost.frame,ret,Nat.add_zero]

end GMP.Search.Schedule.Plant
