import GMP.Queries.Tracks.Registered

/-!
# Representation of a short date in the registry
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
variable {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open GMP.Panels (Front)
open GMP.Shell.Meta (numRows)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)
variable {ℓ : ℕ} {g : Table Badge} {v : Front (Fin (numRows n m))} {ban : Ban}
  {a0 : ArrayOf Badge} {Z : System E}

structure Batch (p : Source E) (Z : System E) (G : Instance (Fin n) (Fin m))
    (ℓ : ℕ) (e : Sides) where
  sizes : Bounds.Input n m ℓ (dates n ℓ)
  level : Fin (numRows n m) → ℕ
  unpaired : ArrayOf Badge → ℕ
  charge : ℕ
  complete : Complete p Z G ℓ e

namespace Batch

variable (b : Batch p Z G ℓ e)

def info : Bounds.Local Badge n m := ⟨blank,badge_scalar,b.level,b.unpaired,b.charge⟩

def plan : Posts.Plan Z (numRows n m) := Bounds.account b.sizes b.info b.complete

theorem local_pay : b.plan.hunt + b.charge + 80 ≤ b.plan.price :=
  Bounds.local_price b.sizes b.info b.complete

theorem spare {i : ℕ} (a : i ≤ ℓ) :
    b.plan.repair+(b.charge+4+(b.plan.descent i+80)) ≤ b.plan.savings :=
  Bounds.local_repair b.sizes b.info b.complete i a

end Batch

variable {cfg : Batch p Z G ℓ e}

structure Date (cfg : Batch p Z G ℓ e) where
  history : Ledger G
  base : Front (Fin (numRows n m))
  extra : ℕ
  labels : ArrayOf Badge → Prop
  files : E → Prop
  count : ∀ a, labels a → cfg.unpaired a ≤ numRows n m
  admit : ∀ a, labels a →
    Admitted history e (board n m ℓ).C (Bounds.length n m)
      (all (span n) (Classes.table blank a) base)

def status (n m ℓ t : ℕ) (y : E) (ids : Array ℕ) (D : Data) :=
  atDate (board n m ℓ) (Bounds.length n m) (width n) t y ids D

namespace Date

variable {x x' : Date cfg} {z : StoreOf E}

def live (x : Date cfg) (z : StoreOf E) :=
  ∃ y ids D, x.files y ∧ x.history.Present (wall ℓ) (span n) D ∧
    z = status n m ℓ x.history.time y ids D

def reserve (x : Date cfg) := x.extra + bank (wall ℓ) (span n) x.history.time

def site (x : Date cfg) : Posts.Date cfg.plan where
  reserve := x.reserve
  index := x.history
  base := x.base
  config := x.live
  labels := x.labels
  active := by
    rintro _ ⟨y,ids,D,_,env,rfl⟩
    exact active (ids := ids) (y := y) (B := board n m ℓ) (e := e) env.sees (clock_bound _)
      (fun _ h => h.elim) (Bounds.length_ge n m) Posts.idle 0 p
  bounded := x.count

theorem change (step : x.history.Goes x'.history ids)
    (new : x'.history.Present (wall ℓ) (span n) D) (y' : x'.files y)
    (nxt : x.base.Refines v) (remaining : x'.base.Refines v)
    (save : ∀ a, x.labels a → x'.labels a) (few : ids.size ≤ 32*ℓ) :
    Posts.Change cfg.plan x.site x'.site v (status n m ℓ x.history.time y ids D) := by
  let P := keep (span n) x.labels v
  have before : Admitted x.history e (board n m ℓ).C (Bounds.length n m) P := by
    rintro z ⟨a,ha,t⟩
    exact x.admit a ha z (all.lower nxt t)
  have after : Admitted x'.history e (board n m ℓ).C (Bounds.length n m) P := by
    rintro z ⟨a,ha,t⟩
    exact x'.admit a (save _ ha) z (all.lower remaining t)
  refine ⟨status n m ℓ x'.history.time y ids D,P,⟨y,ids,D,y',new,rfl⟩,?_,fun _ h => present h⟩
  exact advance new.sees (clock_bound _) before after (Bounds.length_ge n m) step
    (Tracks.few few).1 p

end Date
end GMP.Queries.Tracks
