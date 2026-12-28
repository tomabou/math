import GMP.Thresholds.Reply

/-!
# The comparison program for the two-name regime

The program is uniform in the size of the graph and the length of the
batch. The number of available dates includes the initial state.
-/

namespace GMP.Queries.Thresholds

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

variable {U U' : Journal} {K : Book} {read : E → Book}
variable {C : ℕ} {vr : View Bit read} {q : V → Epoch G} {s s' : V}
open Schedule (Picture ViewAt Relevant)

open GMP.Panels (Front)
open GMP.Shell.Meta (numRows)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)
open Tracks (width wall blank)
variable {k : ℕ} {g : Table Badge} {v v' : Front (Fin (numRows n m))} {ban : Ban}
  {a₀ : ArrayOf Badge} {Z : Tracks.System E}

def frameFor (n m k b : ℕ) := Bounds.t n m (2*k+1) b

def now (q : Epoch G) := q.1.time

def protocol (p : Source E) (vr : View Bit read) (G : Instance (Fin n) (Fin m)) (k b : ℕ) :=
  Ranks.singleLog (port p vr) (pair G (frameFor n m k b).C (k+1)) n m (2*k+1) b now

def Complete (p : Source E) (vr : View Bit read) (a : Tracks.System E)
    (G : Instance (Fin n) (Fin m)) (k b : ℕ) :=
  Bounds.Complete a (protocol p vr G k b) n m (2*k+1) b .pair

structure Engine (p : Source E) (vr : View Bit read) where
  sys : Tracks.System E
  correct : ∀ {n m k b} (G : Instance (Fin n) (Fin m)),
    Bounds.Input n m (2*k+1) b → Nonempty (Complete p vr sys G k b)

theorem compile (p : Source E) (vr : View Bit read) : Nonempty (Engine p vr) := by
  obtain ⟨sys,ok⟩ := Ranks.one (v := .pair) blank Tracks.badge_scalar (.inr rfl) (port p vr)
  exact ⟨sys,fun G h => ok (pair G _ _) now h⟩

def status (n m k b t : ℕ) (y : E) (ids : Array ℕ) (D : Data) :=
  Tracks.atDate (frameFor n m k b) (Bounds.length n m) (width n) t y ids D

def InRange (n m k b : ℕ) := Admitted n m (frameFor n m k b).C (Bounds.length n m)

theorem runs (vr : View Bit read) (p : Source E) (env : l.Sees Q (span n) D)
    (ok : InRange n m k b P) :
    (protocol p vr G k b).active (l,U) (c,r,status n m k b l.time y ids D) P :=
  ⟨rfl,active vr p env (Tracks.clock_bound _) ok (Bounds.length_ge n m)⟩

theorem shift (vr : View Bit read) (p : Source E) (env : l'.Sees Q (span n) D)
    (step : l.Goes l' ids) (old : Follows (k+1) l.time U U')
    (listed : Listed n (k+1) l'.time U' (read y)) (ok : InRange n m k b P) :
    (protocol p vr G k b).next (l,U) (l',U') (0,Posts.idle,status n m k b l.time y ids D)
      (0,Posts.idle,status n m k b l'.time y ids D) P := by
  have prev := step.prepared env
  refine ⟨step.time,runs vr p prev ok,runs vr p env ok,?_,
    stays vr p prev (Tracks.clock_bound _) step old listed (by change 8 ≤ 64; decide)⟩
  rw [step.time]
  rfl

end GMP.Queries.Thresholds
