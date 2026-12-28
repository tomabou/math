import GMP.Depth.Sent
import GMP.Depth.Prefix
import GMP.Depth.Reply

/-!
# The service for the two successive families

The two calendars share the same clock and immutable row names.
An upper index always uses the initial tour. Each lower index
uses the tour of its own opening.
-/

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

def protocol (p : Source E) (vr : View Bit read) (q : Feed E)
    (G : Instance (Fin n) (Fin m)) (k b : ℕ) :=
  Ranks.pairLog (Thresholds.port p vr)
    (Thresholds.upper Calendar.epoch (frameFor n m k b).C (k+1))
    (port q) (lower G (frameFor n m k b).C (k+1)) n m (2*k+1) b Calendar.date

def Complete (p : Source E) (vr : View Bit read) (q : Feed E) (Z : Tracks.System E)
    (G : Instance (Fin n) (Fin m)) (k b : ℕ) :=
  Bounds.Complete Z (protocol p vr q G k b) n m (2*k+1) b .upper

structure Engine (p : Source E) (vr : View Bit read) (q : Feed E) where
  sys : Tracks.System E
  correct : ∀ {n m k b} (G : Instance (Fin n) (Fin m)),
    Bounds.Input n m (2*k+1) b → Nonempty (Complete p vr q sys G k b)

theorem compile (p : Source E) (vr : View Bit read) (q : Feed E) :
    Nonempty (Engine p vr q) := by
  obtain ⟨sys,ok⟩ := Ranks.two blank Tracks.badge_scalar (Thresholds.port p vr) (port q)
  exact ⟨sys,fun G h => ok (Thresholds.upper Calendar.epoch _ _) (lower G _ _) Calendar.date h⟩

structure Available (q : Feed E) (read : E → Book) (k b : ℕ) (A : Calendar G)
    (y : E) : Prop where
  days : A.date ≤ b
  cells : Listed n (k+1) A.date A.pages (read y)
  rows : Stored q A (width n) y
  marks : Entries q A (width n) y

theorem runs (vr : View Bit read) (p : Source E) (env : A.history.Sees Q (span n) D)
    (days : A.date ≤ b)
    (cells : Prefix n (k+1) A.date A.pages (read y))
    (rows : Stored q A (width n) y)
    (ok : InRange n m k b P) :
    (protocol p vr q G k b).active A (c,r,status n m k b A.date y ids D) P := by
  have horizon : A.date ≤ (frameFor n m k b).T := days.trans (Levels.round b)
  exact ⟨rfl,high vr p env (Tracks.clock_bound _) ok (Bounds.length_ge n m) cells horizon
    (by change 8 ≤ 64; decide),ready env (Tracks.clock_bound _) ok (Bounds.length_ge n m)
    (rows _ le_rfl)⟩

end GMP.Queries.Depth

