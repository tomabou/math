import GMP.Depth.Shift
import GMP.Thresholds.Sites

/-!
# The stored data of a two-family batch

The index fixes the actual arrays for all historical preparations.
The edit list is scratch space and can change without changing
any of the recorded coordinates.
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

open GMP.Panels (Front)
open GMP.Shell.Meta (numRows)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)
variable {g : Table Badge} {front : Front (Fin (numRows n m))} {ban : Ban}
  {a₀ : ArrayOf Badge}

structure Batch (p : Source E) (vr : View Bit read) (q : Feed E) (Z : Tracks.System E)
    (G : Instance (Fin n) (Fin m)) (k b : ℕ) where
  sizes : Bounds.Input n m (2*k+1) b
  level : Fin (numRows n m) → ℕ
  charge : ℕ
  complete : Complete p vr q Z G k b

namespace Batch
variable (batch : Batch p vr q Z G k b)

def info : Bounds.Local Badge n m :=
  ⟨blank,Tracks.badge_scalar,batch.level,fun _ => 0,batch.charge⟩

def plan : Posts.Plan Z (numRows n m) :=
  Bounds.account batch.sizes batch.info batch.complete

theorem local_pay : batch.plan.hunt + batch.charge + 80 ≤ batch.plan.price :=
  Bounds.local_price batch.sizes batch.info batch.complete

end Batch

variable {cfg : Batch p vr q Z G k b}

structure Date (cfg : Batch p vr q Z G k b) where
  day : Calendar G
  wall : ℕ
  data : Data
  stored : E
  base : Front (Fin (numRows n m))
  extra : ℕ
  labels : ArrayOf Badge → Prop
  admit : ∀ a, labels a → InRange n m k b (Tracks.all (span n) (Classes.table blank a) base)

namespace Date

variable {stage stage' : Date cfg}

def desk (x : Date cfg) (ids : Array ℕ) :=
  status n m k b x.day.date x.stored ids x.data

def Good (x : Date cfg) :=
  Available q read k b x.day x.stored ∧ x.day.history.Present x.wall (span n) x.data

def live (x : Date cfg) (z : Tracks.StoreOf E) :=
  x.Good ∧ ∃ ids, z = x.desk ids

def reserve (x : Date cfg) :=
  x.extra + Tracks.bank x.wall (span n) x.day.date

def site (x : Date cfg) : Posts.Date cfg.plan where
  reserve := x.reserve
  index := x.day
  base := x.base
  config := x.live
  labels := x.labels
  active := by
    rintro _ ⟨⟨yes,env⟩,ids,rfl⟩
    exact yes.active vr p env.sees (fun _ h => h.elim)
  bounded := fun _ _ => Nat.zero_le _

end Date

end GMP.Queries.Depth

