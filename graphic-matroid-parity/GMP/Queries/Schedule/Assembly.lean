import GMP.Queries.Schedule.Reference
import GMP.Queries.Levels.Complete
import GMP.Queries.Channels.Answer

/-!
# Compiling scalar routines with the calendar

All levels in a family use one implementation of each operation.
The layer number and the arities are static.
-/

namespace GMP.Queries.Schedule

open GMP.Cost Levels Channels
open Anchor (Item Tuple Request)
open Keys (Bit)

structure Routines (R Z : Type) (d b : ℕ) where
  blank : R
  clock : Clock Z
  shift : Z → Run Z
  reader : Net.Reader Z (Item R)
  label : Supply.Labeler Z R d
  prior : Channels.One Z
  cut : Dated Z (ℕ × ℕ) ℕ
  key : Z × ℕ → Run (Z × Request b)
  rate : ℕ → ℕ
  poly : GMP.Structures.Poly rate
  scalar : Scalar Bit R
  get : Expr Bit clock
  move : Checked Bit shift
  probe : Checked Bit reader
  load : Checked Bit label
  fetch : Checked Bit prior
  issue : Checked Bit cut
  read : Checked Bit key

variable {R Z : Type} {v : Kind} {d b a k : ℕ}

def Routines.level (r : Routines R Z d b) (v : Kind) (j : ℕ) : Source R Z d b :=
  ⟨r.blank,header r.clock v j,size r.clock v j,past r.clock v j,r.prior,r.label,
    now r.clock v j,supply r.clock v j r.cut,r.reader,boundary r.clock v j,r.shift,
    ask r.clock v j r.key⟩

theorem Routines.paid (r : Routines R Z d b) (v : Kind) (j : ℕ) : Paid (r.level v j) :=
  ⟨r.scalar,header_checked r.get v j,size_checked r.get v j,past_checked r.get v j,
    r.fetch,r.load,now_checked r.get v j,supply_checked r.get r.issue v j,r.probe,
    boundary_checked r.get v j,r.move,ask_checked r.get r.read v j⟩

def family (r : Routines R Z v.d b) {w : ℕ → ℕ} (pr : Works R a v.d b w)
    (k : ℕ) : Family R Z v a b k :=
  ⟨r.level v,w,fun h => cap h (r.rate h),r.paid v,pr,cap_poly r.poly⟩

def instant (p : Clock Z) {Y : Type} (f : Z × ℕ → Run (Z × Y)) (z : Z) :=
  Cost.bind (p z) fun w => f (z,w.2)

theorem instant_checked {p : Clock Z} {Y : Type} {f : Z × ℕ → Run (Z × Y)}
    (a : Expr Bit p) (c : Checked Bit f) : Checked Bit (instant p f) := by certify_cost

def Routines.last (r : Routines R Z d b) : End R Z d b :=
  ⟨r.blank,r.label,instant r.clock r.key,bits r.clock,r.shift⟩

theorem Routines.paid_last (r : Routines R Z d b) : EndPaid r.last :=
  ⟨r.scalar,r.load,instant_checked r.get r.read,bits_checked r.get,r.move⟩

def bottom (r : Routines R Z d b) {w : ℕ → ℕ} (pr : EndWorks R d b w) :
    Bottom R Z d b :=
  ⟨r.last,w,fun h => cap h (r.rate h),r.paid_last,pr,cap_poly r.poly⟩

end GMP.Queries.Schedule
