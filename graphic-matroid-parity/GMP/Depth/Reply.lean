import GMP.Depth.Answer

/-! # Corrected comparison at the requested opening -/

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

def AtDate (q : Feed E) (A : Calendar G) (ids : Array ℕ) (y : E) (D : Data)
    (C H L h c : ℕ) (r : GMP.Panels.Dispatch.Request)
    (P : Item Badge → Prop) (f : Badge → Bit) (i : ℕ) :=
  ∃ z, result ((port q).col (((ids,y),D),i,c,r)) ((ids,y),D) z
    ((port q).rate h) ∧ Small h 4 (c,z) ∧
    Lift (A.cuts C H i) c L ((lower G C H).items A i c) (tokens 4 z) P f

attribute [local irreducible] readCol Tracks.ranks

theorem reply (env : A.history.Sees Q bits D) (fit : bits ≤ h)
    (on : FitsRows A i c P) (big : room n m ≤ L) (small : L ≤ 2^h)
    (lane : c < C) (cc : C ≤ 2^h) (paid : result (q.col (y,i,c,r)) y v (q.rate h))
    (sz : Fits n m L v) (hi : i ≤ A.date)
    (hit : Represents (A.cuts C H i) c L A i v P f) :
    AtDate q A ids y D C H L h c r P f i := by
  have ok := readCol_spec (ids := ids) env hi paid
  refine ⟨key A.history i c v,⟨ok.1,ok.2.trans ?_⟩,
    ⟨lane.trans_le cc,?_⟩,acts hit on sz⟩
  · change _ ≤ rate q h
    have := Tracks.price_mono 4 (Tracks.travel_mono fit)
    unfold rate
    omega
  have bound : Within 4 (key A.history i c v) L := by
    rw [key]
    split
    · exact ticket_fit sz.1 sz.2.1
    exact ranks_fit hi big _ _
  exact fun _ j => (bound _ j).trans_le small

end GMP.Queries.Depth

