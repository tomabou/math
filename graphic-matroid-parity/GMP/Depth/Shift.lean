import GMP.Depth.Protocol

/-! # One clock update for both families of openings -/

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

theorem Available.active (yes : Available q read k b A y)
    (vr : View Bit read) (p : Source E) (env : A.history.Sees Q (span n) D)
    (ok : InRange n m k b P) :
    (protocol p vr q G k b).active A (c,r,status n m k b A.date y ids D) P :=
  runs vr p env yes.days (current yes.cells) yes.rows ok

theorem shift (vr : View Bit read) (p : Source E) (env : A'.history.Sees Q (span n) D)
    (step : Calendar.Follows (k+1) A A' ids) (yes : Available q read k b A' y)
    (ok : InRange n m k b P) :
    (protocol p vr q G k b).next A A' (0,Posts.idle,status n m k b A.date y ids D)
      (0,Posts.idle,status n m k b A'.date y ids D) P := by
  have prev := step.step.prepared env
  have next : A'.date = A.date+1 := step.step.time
  have le : A.date ≤ b := (Nat.le_succ _).trans (next.ge.trans yes.days)
  refine ⟨next,runs vr p prev le (prior yes.cells step) (yes.rows.before step) ok,
    yes.active vr p env ok,?_,?_,?_⟩
  · rw [next]
    rfl
  · exact Thresholds.upper_stays (B := frameFor n m k b) (q := Calendar.epoch) vr p prev
      (Tracks.clock_bound _) step.step step.old yes.cells (by change 8 ≤ 64; decide) rfl rfl
  exact sent prev (Tracks.clock_bound _) step yes.marks (B := frameFor n m k b)
    (by change 16 ≤ 64; decide)

end GMP.Queries.Depth

