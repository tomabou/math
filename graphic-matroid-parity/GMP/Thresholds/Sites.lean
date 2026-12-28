import GMP.Thresholds.Program

/-! # The label array stays fixed while the old tours accumulate -/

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

structure Batch (p : Source E) (vr : View Bit read) (Z : Tracks.System E)
    (G : Instance (Fin n) (Fin m)) (k b : ℕ) where
  sizes : Bounds.Input n m (2*k+1) b
  level : Fin (numRows n m) → ℕ
  charge : ℕ
  complete : Complete p vr Z G k b

namespace Batch
variable (batch : Batch p vr Z G k b)

def info : Bounds.Local Badge n m :=
  ⟨blank,Tracks.badge_scalar,batch.level,fun _ => 0,batch.charge⟩

def plan : Posts.Plan Z (numRows n m) :=
  Bounds.account batch.sizes batch.info batch.complete

theorem local_pay : batch.plan.hunt + batch.charge + 80 ≤ batch.plan.price :=
  Bounds.local_price batch.sizes batch.info batch.complete

end Batch

variable {cfg : Batch p vr Z G k b}

structure Date (cfg : Batch p vr Z G k b) where
  history : Ledger G
  pages : Journal
  base : Front (Fin (numRows n m))
  extra : ℕ
  labels : ArrayOf Badge → Prop
  files : E → Prop
  admit : ∀ a, labels a → InRange n m k b (Tracks.all (span n) (Classes.table blank a) base)

namespace Date

variable {stage stage' : Date cfg}

def live (x : Date cfg) (z : Tracks.StoreOf E) :=
  ∃ y ids D, x.files y ∧ x.history.Present (wall (2*k+1)) (span n) D ∧
    z = status n m k b x.history.time y ids D

def reserve (x : Date cfg) :=
  x.extra + Tracks.bank (wall (2*k+1)) (span n) x.history.time

def site (x : Date cfg) : Posts.Date cfg.plan where
  reserve := x.reserve
  index := (x.history,x.pages)
  base := x.base
  config := x.live
  labels := x.labels
  active := by
    rintro _ ⟨y,ids,D,_,env,rfl⟩
    exact runs vr p env.sees (fun _ h => h.elim)
  bounded := fun _ _ => Nat.zero_le _

theorem change (step : stage.history.Goes stage'.history ids)
    (new : stage'.history.Present (wall (2*k+1)) (span n) D)
    (old : Follows (k+1) stage.history.time stage.pages stage'.pages)
    (paper : Listed n (k+1) stage'.history.time stage'.pages (read y))
    (updated : stage'.files y)
    (lo : stage.base.Refines v) :
    Posts.Change cfg.plan stage.site stage'.site v
      (status n m k b stage.history.time y ids D) := by
  let P := Tracks.keep (span n) stage.labels v
  have before : InRange n m k b P := by
    rintro z ⟨a,ha,t⟩
    exact stage.admit a ha z (Tracks.all.lower lo t)
  refine ⟨status n m k b stage'.history.time y ids D,P,⟨y,ids,D,updated,new,rfl⟩,?_,
    fun _ h => Tracks.present h⟩
  exact shift vr p new.sees step old paper before

end Date
end GMP.Queries.Thresholds
