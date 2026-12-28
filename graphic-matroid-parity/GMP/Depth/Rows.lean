import GMP.Depth.Calendar

/-! # Admissibility of the new labels, including padding -/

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
variable {A A' : Calendar G} {C : ℕ}

def lower (G : Instance (Fin n) (Fin m)) (C H : ℕ) : Picture Badge (Calendar G) .lower :=
  ⟨fun _ _ _ => True,fun A i x => label A.history i x (A.rows i x.2),
    fun A => A.cuts C H⟩

theorem ranks_fit (hi : i ≤ l.time) (le : room n m ≤ L) (d : ℕ) (v : Tuple d) :
    Within d (Tracks.applyRanks (rank l i) d v) L := by
  intro a ha
  rw [Tracks.apply_tokens] at ha
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
  unfold rank Tracks.rank
  split
  · exact ((l.real _ hi).ordered.bound (by assumption)).trans_le le
  unfold room at le
  omega

theorem stamp_fit (hi : i+1 < L) : Within 3 (stamp i) L := by
  intro x hx
  change x ∈ tokens 2 (Tracks.tag i) ++ [0,0,0,0] at hx
  rcases List.mem_append.mp hx with h|h
  · exact Tracks.tag_fits hi x h
  simp at h
  omega

theorem ticket_fit {w : Tracks.Twins} (hl : w.1 < L) (hr : w.2 < L) : Within 4 (ticket w) L := by
  intro x hx
  change x ∈ tokens 3 (Tracks.request w) ++ [0,0,0,0,0,0,0,0] at hx
  rcases List.mem_append.mp hx with h|h
  · exact Tracks.request_fits hl hr x h
  simp at h
  omega

theorem view (on : Thresholds.Admitted n m C L P)
    (le : room n m ≤ L) (hi : i ≤ A.date) : ViewAt (lower G C H) A i C L P := by
  refine ⟨fun _ _ => trivial,fun x a => ⟨(on x a).1,?_⟩,fun _ _ => trivial⟩
  change Within 3 (label A.history i x (A.rows i x.2)) L
  rw [label]
  split
  · exact stamp_fit (on x a).2.1
  exact ranks_fit hi le _ _

theorem ready (env : A.history.Sees Q bits D) (fit : bits ≤ h)
    (on : Thresholds.Admitted n m B.C L P) (big : room n m ≤ L)
    (a : ∀ u, result (q.row (y,A.date,u)) y (A.rows A.date u) (q.rate h)) :
    Ranks.Ready (port q) (lower G B.C H) B L h A.date A ((ids,y),D) P := by
  refine ⟨fun _ hi => view on big hi.1,?_,fun e => (by cases e),fun _ => A.fresh⟩
  intro x
  have read := readRow_spec (ids := ids) (z := x) env le_rfl (a x.2)
  refine ⟨read.1,read.2.trans ?_⟩
  change _ ≤ rate q h
  have := Tracks.price_mono 3 (Tracks.travel_mono fit)
  unfold rate
  omega

end GMP.Queries.Depth

