import GMP.Queries.Tracks.Class

/-!
# The four axes of a physical search

A row has a slot for reporting, a step number for private links,
and two pairs of permanent tokens. Only the latter are used in a
physical channel.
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

def coordinates (L : ℕ) (A : ℕ → ℕ) (z : Item Badge) : Pairs :=
  if Classes.family z.1 then tag z.2.2.1
  else order (applyRanks (rank L A) 2 z.2.2.2)

def row (z : Data × RowAt Badge) : Run (Data × Pairs) :=
  branch (select z.2.2.1)
    (fun _ => Cost.bind (Cost.add z.2.2.2.2.1 1) fun k =>
      ret (z.1,(z.2.2.2.2.1,k),0,0))
    (fun _ => Cost.bind (ranks 2 (z.1,z.2.1,z.2.2.2.2.2)) fun v =>
      Cost.bind (sortBoth v.2) fun w => ret (v.1,w))

theorem row_checked : Checked Bit row := by
  unfold row
  certify_cost [select_expr,ranks_checked 2,sortBoth_expr]

theorem row_spec (e : Snapshot G Q bits t rot s a D) (hi : i ≤ t) (z : Item Badge) :
    Port.result (row (D,i,z)) D (coordinates (room n m) (a i) z)
      (price 2 (travelCost bits)+14) := by
  have ok := ranks_spec e hi 2 z.2.2.2
  simp only [Port.result,row,select_eq,branch,Cost.bind,Cost.add,ret,ok.1,
    sortBoth_eq (applyRanks (rank (room n m) (a i)) 2 z.2.2.2),
    coordinates,tag]
  have := ok.2
  split <;> exact ⟨rfl,by omega⟩

def readRow (z : (E × Data) × RowAt Badge) : Run ((E × Data) × Pairs) :=
  let u := Cost.frame row (z.1.1,z.1.2,z.2)
  (((u.1.1,u.1.2.1),u.1.2.2),u.2)

theorem readRow_checked : Checked Bit (readRow (E := E)) := by
  certify_cost [row_checked]

theorem readRow_spec (e : Snapshot G Q bits t rot s a D) (hi : i ≤ t) (y : E)
    (z : Item Badge) :
    Port.result (readRow ((y,D),i,z)) (y,D) (coordinates (room n m) (a i) z)
      (price 2 (travelCost bits)+14) := by
  have ok := row_spec e hi z
  simp only [Port.result,readRow,frame,ok.1]
  exact ⟨trivial,ok.2⟩

theorem tokens_perm {A : ℕ → ℕ} (off : Classes.family c = false)
    (valid : Within 2 u.2.2 L) :
    (tokens 2 (coordinates L A (c,u))).Perm ((tokens 2 u.2.2).map A) := by
  simp only [coordinates,off,Bool.false_eq_true,↓reduceIte]
  have z := perm (applyRanks (rank L A) 2 u.2.2)
  exact z.trans (List.Perm.of_eq (apply_valid (f := A) (d := 2) (y := u.2.2) valid))

end GMP.Queries.Tracks
