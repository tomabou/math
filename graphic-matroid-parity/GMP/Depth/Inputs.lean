import GMP.Depth.Feed

/-! # Reading a lower label and the two upper faces -/

namespace GMP.Queries.Depth

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open Thresholds (Book Journal level Follows Listed)
open Ranks (RowAt ColAt)
open Ranks.Port (result)
open Schedule (Picture ViewAt Relevant)
open GMP.Structures.Generation (WithState)

variable {q : Feed E} {z : Item Badge} {v : Choice} {u₀ : Row} {v₀ : Pair}

def readRow (q : Feed E) (z : Memory E × RowAt Badge) : Run (Memory E × Row) :=
  branch (Tracks.select z.2.2.1)
    (fun _ => Cost.bind (Cost.add z.2.2.2.2.1 1) fun k =>
      ret (z.1,((z.2.2.2.2.1,k),(0:ℕ),(0:ℕ)),Anchor.zero 2))
    (fun _ =>
      Cost.bind (frame q.row ((z.1.1.1,z.1.2,z.2.1),z.1.1.2,z.2.1,z.2.2.2)) fun a =>
      let b := frame (Tracks.ranks 3) ((a.1.1,a.2.1),a.1.2.1,a.1.2.2,a.2.2)
      (((b.1.1,b.1.2.1),b.1.2.2),b.2))

theorem readRow_checked (q : Feed E) : Checked Bit (readRow q) := by
  unfold readRow
  certify_cost [Tracks.select_expr,q.getRow,Tracks.ranks_checked 3]

theorem readRow_spec (seen : l.Sees Q bits D) (hi : i ≤ l.time)
    (a : result (q.row (y,i,z.2)) y u₀ (q.rate h)) :
    result (readRow q (((ids,y),D),i,z)) ((ids,y),D) (label l i z u₀)
      (q.rate h + Tracks.price 3 (travelCost bits)+8) := by
  have ok := seen.ranks hi 3 u₀
  have := ok.2
  have := a.2
  cases hc : Classes.family z.1 <;>
    simp only [result,readRow,Tracks.select_eq,branch,Cost.bind,ret,label,Cost.add,hc,
      Bool.false_eq_true,↓reduceIte,frame,a.1,ok.1]
  · exact ⟨rfl,by omega⟩
  exact ⟨rfl,by omega⟩

def readCol (q : Feed E) (z : Memory E × ColAt) : Run (Memory E × Pair) :=
  Cost.bind (frame q.col ((z.1.1.1,z.1.2,z.2.1,z.2.2.1),z.1.1.2,z.2)) fun a =>
  let b := frame resolve ((a.1.1,a.2.1),a.1.2.1,a.1.2.2.1,a.1.2.2.2,a.2.2)
  (((b.1.1,b.1.2.1),b.1.2.2),b.2)

theorem readCol_checked (q : Feed E) : Checked Bit (readCol q) := by
  unfold readCol
  certify_cost [q.getCol,resolve_checked]

theorem readCol_spec (seen : l.Sees Q bits D) (hi : i ≤ l.time)
    (a : result (q.col (y,i,c,r)) y v (q.rate h)) :
    result (readCol q (((ids,y),D),i,c,r)) ((ids,y),D) (key l i c v)
      (q.rate h + Tracks.price 4 (travelCost bits)+8) := by
  have ok := resolve_spec seen hi c v
  have := ok.2
  have := a.2
  simp only [result,readCol,Cost.bind,frame,a.1,ok.1]
  exact ⟨trivial,by omega⟩

end GMP.Queries.Depth

