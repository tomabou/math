import GMP.Thresholds.Book

/-! # Reading a selected threshold by its rank on the opening date -/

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

def pulse (read : E → Book) (z : Memory E × CutAt) :=
  Cost.bind (locate (read z.1.1.2,z.2.2)) fun x =>
  let v := Cost.frame Tracks.point (z.1.1,z.1.2,z.2.1,x)
  (((v.1.1,v.1.2.1),v.1.2.2),v.2)

theorem pulse_checked (vr : View Bit read) : Checked Bit (pulse read) := by
  have instr : Expr Bit (fun z : Memory E × CutAt => locate (read z.1.1.2,z.2.2)) :=
    .input (.pair (.comp (.snd (.fst (.fst .arg))) vr) (.snd (.snd .arg))) locate_expr
  have next : Move Bit (fun z : (Memory E × CutAt) × ℕ =>
      (z.1.1.1,z.1.1.2,z.1.2.1,z.2)) := by certify_cost
  have done : Move Bit (fun z : (Array ℕ × E) × Data × ℕ =>
      ((z.1,z.2.1),z.2.2)) := by certify_cost
  exact Checked.bind instr (.output (.input next (.frame Tracks.point_checked)) done)

def pointAt (l : Ledger G) (K : Book) (i t c j : ℕ) :=
  Tracks.rank (room n m) (l.pos i) (position K t c j)

theorem pulse_spec (env : l.Sees Q bits D) (hi : i ≤ l.time) (ids : Array ℕ) (y : E)
    (read : E → Book) (t c j : ℕ) :
    Port.result (pulse read (((ids,y),D),i,t,c,j)) ((ids,y),D)
      (pointAt l (read y) i t c j) (travelCost bits+28) ∧
      pointAt l (read y) i t c j < room n m := by
  obtain ⟨_,_,_,lt,snap,eq⟩ := env
  have ok := Tracks.point_spec snap (hi.trans lt) (position (read y) t c j)
  have small := Tracks.rank_lt snap (hi.trans lt) (position (read y) t c j)
  rw [eq _ hi] at ok small
  refine ⟨?_,small⟩
  obtain ⟨val,paid⟩ := locate_spec (read y) t c j
  simp only [Port.result,pulse,Cost.bind,frame,val,ok.1,pointAt]
  have := ok.2
  exact ⟨trivial,by omega⟩

theorem Listed.exposes (listed : Listed n H b U K) (old : t < b)
    (fit : level n c < H) (l : Ledger G) (i j : ℕ) :
    pointAt l K i t c j = Tracks.rank (room n m) (l.pos i)
      (Anchor.select 3 (U t (level n c),j)).1 := by
  rw [pointAt,listed.get old fit]

end GMP.Queries.Thresholds
