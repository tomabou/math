import GMP.Depth.Inputs

/-! # Supplying a new threshold from an older opening -/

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

def mark (q : Feed E) (z : Memory E × CutAt) : Run (Memory E × ℕ) :=
  Cost.bind (frame q.mark ((z.1.1.1,z.1.2,z.2.1,z.2.2.2.2),
    z.1.1.2,z.2.1,z.2.2.1,z.2.2.2.1)) fun a =>
  Cost.bind (frame (Tracks.ranks 4) ((a.1.1,a.2.1,a.1.2.2.2),a.1.2.1,a.1.2.2.1,a.2.2)) fun b =>
  Cost.bind (Anchor.select 4 (b.2.2,b.1.2.2)) fun a =>
    ret (((b.1.1,b.1.2.1),b.2.1),a)

theorem mark_checked (q : Feed E) : Checked Bit (mark q) := by
  unfold mark
  certify_cost [q.getMark,Tracks.ranks_checked 4,Anchor.select_expr 4]

theorem mark_spec (seen : l.Sees Q bits D) (hi : i ≤ l.time)
    (a : result (q.mark (y,i,t,c)) y v₀ (q.rate h)) (j : ℕ) :
    result (mark q (((ids,y),D),i,t,c,j)) ((ids,y),D) (point l i j v₀)
      (q.rate h + Tracks.price 4 (travelCost bits)+19) := by
  have ok := seen.ranks hi 4 v₀
  have := ok.2
  have := a.2
  have ee := Anchor.select_cost 4
    (Tracks.applyRanks (Tracks.rank (room n m) (l.pos i)) 4 v₀) j
  simp only [result,mark,Cost.bind,ret,frame,a.1,ok.1]
  exact ⟨rfl,by omega⟩

def rate (q : Feed E) (h : ℕ) :=
  q.rate h + Tracks.price 3 (travelCost h) + Tracks.price 4 (travelCost h) + 19

theorem rate_poly (q : Feed E) : Poly (rate q) :=
  ((q.poly.add (Tracks.price_poly Tracks.travel_poly 3)).add
    (Tracks.price_poly Tracks.travel_poly 4)).add (Poly.const 19)

def port (q : Feed E) : Port Badge (Memory E) 2 4 :=
  ⟨readRow q,readCol q,mark q,readRow_checked q,readCol_checked q,mark_checked q,rate q,rate_poly q⟩

end GMP.Queries.Depth

