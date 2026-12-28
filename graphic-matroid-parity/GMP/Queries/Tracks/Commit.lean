import GMP.Queries.Tracks.Query
import GMP.Time.Copy

/-!
# Charging the simultaneous change and its retained list

The append operation consumes a list of toggled identifiers. The
same list is also needed to issue the thresholds at the open dates.
The two arrays are produced by an explicit copy.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
variable {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open GMP.Reduction.ArrayCode (keep)

def twinLoop (s : CopyState ℕ) : Run (Array ℕ × Array ℕ) :=
  let z := loop s.1.2 (copyCell 0) s
  ((z.1.1.1,z.1.2),z.2)

def twin (v : Array ℕ) :=
  Cost.bind (Cost.size v) fun n => Cost.bind (extend (v,n) n 0) twinLoop

theorem twinLoop_checked : Checked Bit twinLoop := by
  have h := Checked.loop (F := Bit) (n := fun s : CopyState ℕ => s.1.2)
    (.snd (.fst .arg)) (copyCell_checked .index 0)
  have mv : Move Bit (fun s : CopyState ℕ => (s.1.1,s.2)) := by certify_cost
  have q := Checked.output h mv
  exact q

theorem twin_checked : Checked Bit twin := by
  unfold twin
  certify_cost [twinLoop_checked]

theorem twin_eq (a : Array ℕ) : twin a = ((a,a),5+8*a.size) := by
  have eq (n : ℕ) :
      (loop n (copyCell 0) ((a,a.size),Array.replicate a.size 0)).1.1.1 = a := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [loop_succ]
      exact ih
  have r : twin a = keep a (copy 0 a) := by
    simp only [twin,twinLoop,copy,copyLoop,Cost.bind,Cost.size,Cost.extend,alloc,GMP.Reduction.ArrayCode.keep,eq]
  rw [r,copy_eq]
  rfl

def commit (z : Data × Array ℕ) : Run (Array ℕ × Data) :=
  Cost.bind (frame twin z) fun u => frame (fun p => History.append p.1 p.2)
    (u.2.1,u.1,u.2.2)

theorem commit_checked : Checked Bit commit := by
  have mv : Move Bit (fun u : Data × Array ℕ × Array ℕ => (u.2.1,u.1,u.2.2)) :=
    by certify_cost
  have q := Checked.pipe (Checked.frame twin_checked)
    (Checked.input mv (.frame checkedAppendMovement))
  exact q

def bank (Q bits t : ℕ) := credit bits Q t bits
def pay (Q bits k : ℕ) := appendCost bits Q k + 6 + 8*k

theorem commit_spec (h : l.Present Q bits D) (tree : Spanning (n+1) (2*m+n) (home G) s)
    (ed : Edits (2*m+n) (l.tree l.time) s ids)
    (few : 2*ids.size+1 ≤ Q) (fit : (l.time+1)*Q ≤ 2^bits) :
    let z := commit (D,ids)
    (∃ l' : Ledger G, l.Goes l' ids ∧ l'.tree l'.time = s ∧
      l'.Present Q bits z.1.2 ∧ z.1.1 = ids) ∧
      z.2 + bank Q bits (l.time+1) ≤ pay Q bits ids.size + bank Q bits l.time := by
  obtain ⟨⟨l',step,new,seen⟩,bill⟩ := h.step tree ed few fit
  simp only [commit,Cost.bind,frame,twin_eq,bank,pay]
  exact ⟨⟨l',step,new,seen,trivial⟩,by omega⟩

end GMP.Queries.Tracks
