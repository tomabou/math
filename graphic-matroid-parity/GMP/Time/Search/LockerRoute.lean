import GMP.Time.Search.LockerAppend
import GMP.Time.Search.LockerHand

/-!
# Adding each occurrence and any inherited incidence to the two output streams
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

abbrev Port := State × Batch
abbrev Entry := Port × Piece × Bool

def give (z : Visit × Bool) : Run Lane :=
  Cost.branch (ret z.2) (fun _ => pass z.1) (fun _ => Print.cleared 0)

def offer (z : (State × Piece) × Decision) : Run State :=
  Cost.branch (ret z.2.1.1) (fun _ => append (z.1.1,z.1.2,z.2.2)) (fun _ => ret z.1.1)

def route (z : Entry) : Run Port :=
  let q := z.1.1.1.1
  Cost.bind (inspect (q,z.2.1)) fun d =>
  Cost.bind (give (((q,z.2.1),d.1.2),z.2.2)) fun e =>
  Cost.bind (Cost.frame publish (((z.1.1,z.2.1),d),e,z.1.2)) fun t =>
  Cost.bind (Cost.frame offer (t.2,t.1)) fun u => ret (u.2,u.1)

theorem give_expr : Expr Bit give := by certify_cost [pass_expr,Print.cleared_expr]
theorem offer_checked : Checked Bit offer := by certify_cost [append_checked]
theorem route_checked : Checked Bit route := by
  certify_cost [inspect_expr,give_expr,publish_checked,offer_checked]

def added (a : Site) (i : ℕ) (p : Piece) (old : Bool) : Relation :=
  fun u v => old = true ∧ transfer a i p u v

theorem give_spec (g : Print.Given a N K H i m) (h : Piece.Valid a N p)
    {t : Bool} (y : t = true ↔ seen a i p) (old : Bool) :
    let z := give (((Print.request a m i,p),t),old)
    Print.Sends z.1 (added a i p old) ∧ z.2 ≤ 16581 := by
  obtain ⟨u,c⟩ := pass_spec g h y
  have w := u.forbid old
  cases old with
  | false => exact ⟨w,by simp [give,Cost.branch,ret,Print.cleared]⟩
  | true => exact ⟨w,by simp only [give,Cost.branch,ret,ite_true]; omega⟩

variable (g : Ready a N K H n i m v r) (h : Piece.Valid a N p)
include g h

theorem offer_spec (L : List Piece) (x : Tickets) {t : Bool} (u : Bool)
    (f : t = true ↔ stays a i p) :
    ∃ d, offer (((request a m v r i,data a i L,x),p),(t,u),a.place i,p.tokens a.board) =
      ((request a m v r i,data a i (L++keep a i [p]),keepNote x a i (keep a i [p])),d) ∧
      d ≤ 289 := by
  rw [keep_one]
  cases t with
  | false =>
    have v : ¬stays a i p := fun y => Bool.false_ne_true (f.mpr y)
    refine ⟨1,?_,by decide⟩
    simp only [offer,Cost.branch,ret,Bool.false_eq_true,ite_false,ite_eq_right v,keepNote_nil,
      List.append_nil]
  | true =>
    obtain ⟨d,e,c⟩ := append_spec g h L x
    refine ⟨0+d+1,?_,by omega⟩
    simp only [offer,Cost.branch,ret,ite_true,ite_eq_left (f.mp rfl),e]

end GMP.Search.Wire.Locker

