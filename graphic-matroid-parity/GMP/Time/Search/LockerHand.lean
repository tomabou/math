import GMP.Time.Search.LockerJudge

/-!
# Single-row arc output for a terminal inherited from a parent
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

def transfer (a : Site) (i : ℕ) (p : Piece) : Relation :=
  if p.src then
    fun u v => regionAt a.board a.tree i p.rank ∧
      Print.source p.id (· = a.terminalIn p.col i p.rank true) u v
  else
    Print.sink p.id (a.directOut p.path p.row i false)

abbrev Visit := (Print.Request × Piece) × Bool

def pass (z : Visit) : Run Lane :=
  let p := z.1.2
  Cost.branch (ret p.2.1)
    (fun _ => Cost.branch (ret z.2)
      (fun _ => Print.admit (z.1.1,(p.1.1,p.2.2.1.1,p.2.2.1.2),true))
      (fun _ => Print.cleared 0))
    (fun _ => Cost.bind (marksRead (z.1.1.1.1.1,p.2.2.2.2)) fun b =>
      Print.contact (z.1.1,(p.1.1,p.2.2.2.1,p.2.2.2.2,b),false,false))

theorem pass_expr : Expr Bit pass := by
  certify_cost [Print.admit_expr,Print.cleared_expr,marksRead_checked,Print.contact_expr]

theorem pass_spec (g : Print.Given a N K H i m) (h : Piece.Valid a N p)
    {t : Bool} (y : t = true ↔ seen a i p) :
    let z := pass ((Print.request a m i,p),t)
    Print.Sends z.1 (transfer a i p) ∧ z.2 ≤ 16580 := by
  cases j : p.src with
  | true =>
    obtain ⟨w,c⟩ := Print.admit_spec g p.id p.col p.rank true
    have l := (w.forbid t).change (Q:=transfer a i p) (by
      intro u v
      simp only [transfer,j,ite_true,y,seen_point j])
    simp only [Piece.id,col,rank] at l c
    simp only [src] at j
    simp only [pass,Cost.branch,ret,j,ite_true,Print.cleared]
    cases t with
    | false => exact ⟨l,by simp⟩
    | true => exact ⟨l,by simp only [ite_true]; omega⟩
  | false =>
    obtain ⟨w,c⟩ := Print.contact_spec g h.ink p.id p.row false false
    have l := w.change (Q:=transfer a i p) (by
      intro u v
      simp [transfer,j,Print.channel,Print.sink])
    simp only [Print.letter,Piece.id,row,Piece.path] at l c
    simp only [src] at j
    simp only [pass,Cost.branch,ret,j,Bool.false_eq_true,ite_false,Cost.bind,marksRead_eq]
    simp only [Print.request] at c ⊢
    exact ⟨l,by omega⟩

end GMP.Search.Wire.Locker

