import GMP.Depth.Sites

/-! # Installing the next certified numerical record -/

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
variable {U U' : Journal} {K : Book} {read : E → Book} {vr : View Bit read}
open Thresholds (frameFor status InRange)
open Tracks (width blank)
variable {k : ℕ} {Z : Tracks.System E}

open GMP.Panels (Front)
open GMP.Shell.Meta (numRows)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)
variable {g : Table Badge} {front : Front (Fin (numRows n m))} {ban : Ban}
  {a₀ : ArrayOf Badge}
variable {cfg : Batch p vr q Z G k b} {stage stage' : Date cfg}
open Tracks (allowed)

namespace Date

def before (stage : Date cfg) (ids : Array ℕ) :=
  status n m k b (stage.day.date-1) stage.stored ids stage.data

theorem change (step : Calendar.Follows (k+1) stage.day stage'.day ids)
    (new : stage'.Good) (lo : stage.base.Refines front) :
    Posts.Change cfg.plan stage.site stage'.site front
      (status n m k b stage.day.date stage'.stored ids stage'.data) := by
  let P := Tracks.keep (span n) stage.labels front
  have valid : InRange n m k b P := by
    rintro z ⟨a,ha,t⟩
    exact stage.admit a ha z (Tracks.all.lower lo t)
  refine ⟨stage'.desk ids,P,⟨new,ids,rfl⟩,?_,fun _ h => Tracks.present h⟩
  exact shift vr p new.2.sees step new.1 valid

end Date

def Lower (stage : Date cfg) (r : GMP.Panels.Dispatch.Request) (c : ℕ)
    (P : Item Badge → Prop) (f : Badge → Bit) :=
  ∀ i ≤ stage.day.date, ∃ v,
    result (q.col (stage.stored,i,c,r)) stage.stored v (q.rate (width n)) ∧
    Fits n m (Bounds.length n m) v ∧ FitsRows stage.day i c P ∧
    Represents (stage.day.cuts (frameFor n m k b).C (k+1) i)
      c (Bounds.length n m) stage.day i v P f

def Upper (stage : Date cfg) (r : GMP.Panels.Dispatch.Request) (c : ℕ)
    (P : Item Badge → Prop) (f : Badge → Bit) :=
  ∃ w, Tracks.Fits n m (Bounds.length n m) w ∧
    result (p.run (stage.stored,c,r)) stage.stored w (p.rate (width n)) ∧
    Thresholds.Represents (Thresholds.cuts (frameFor n m k b).C (k+1) stage.day.epoch 0)
      c (Bounds.length n m) (stage.day.history.pos 0) w P f

def Acts (stage : Date cfg) (front : Front (Fin (numRows n m))) (g : Table Badge)
    (r : GMP.Panels.Dispatch.Request) (d : ℕ) (f : Badge → Bit) :=
  d < 2*(2*k+1) ∧ ∃ ρ, ∀ j < 2*span n,
    let c := d*(2*span n)+j
    let P := allowed (span n) g front r.2.2 c
    Upper stage r c P (Classes.gate ρ j f) ∧ Lower stage r c P (Classes.gate ρ j f)

end GMP.Queries.Depth

