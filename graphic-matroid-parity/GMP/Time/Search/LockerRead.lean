import GMP.Time.Search.PieceHold

/-!
# Recording all marks contributed by one occurrence
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

abbrev Data := Array Piece × Array ℕ
def data (a : Site) (i : ℕ) (L : List Piece) : Data := (L.toArray,(labels a i L).toArray)

abbrev Target := (Store × Shape) × Four
abbrev Book := Target × Array ℕ

theorem savePiece : Checked Bit (Cost.appendCell (Y:=Piece)) :=
  .appendCell (.scalar piece_scalar)
theorem saveMark : Checked Bit (Cost.appendCell (Y:=ℕ)) :=
  .appendCell (.scalar .index)

def visit (z : Book × ℕ) : Run Book :=
  Cost.branch (probe (z.1.1.1,z.2))
    (fun _ => Cost.frame Cost.appendCell (z.1.1,z.1.2,z.2)) (fun _ => ret z.1)

def weigh (z : Book) : Run Book :=
  Cost.bind (visit (z,z.1.2.1)) fun t =>
  Cost.bind (visit (t,t.1.2.2.1)) fun u =>
  Cost.bind (visit (u,u.1.2.2.2.1)) fun v =>
  visit (v,v.1.2.2.2.2)

theorem visit_checked : Checked Bit visit := by certify_cost [probe_expr,saveMark]
theorem weigh_checked : Checked Bit weigh := by certify_cost [visit_checked]

def target (a : Site) (i : ℕ) (p : Piece) : Target := ((a.board,a.place i),p.tokens a.board)

theorem visit_spec (a : Site) (i : ℕ) (p : Piece) (R : List ℕ) (e : ℕ) :
    let z := target a i p
    ∃ d, visit ((z,R.toArray),e) =
      ((z,(R++[e].filter (take a i)).toArray),d) ∧ d ≤ 24 := by
  have c : (probe ((a.board,a.place i),e)).2 ≤ 19 := (punctured_spec _ e _ e le_rfl).2
  by_cases h : take a i e = true
  · refine ⟨(probe ((a.board,a.place i),e)).2+4+1,?_,by omega⟩
    have u : (probe ((a.board,a.place i),e)).1 = true := h
    simp only [visit,target,Cost.branch,u,ite_true,Cost.frame,Cost.appendCell,
      List.filter_cons_of_pos h,List.filter_nil]
    congr 2
    exact Array.toList_inj.mp (by simp)
  refine ⟨(probe ((a.board,a.place i),e)).2+0+1,?_,by omega⟩
  have u : ¬(probe ((a.board,a.place i),e)).1 = true := h
  simp only [visit,target,Cost.branch,Bool.eq_false_iff.mpr u,Bool.false_eq_true,ite_false,ret,List.filter_cons_of_neg h,
    List.filter_nil,List.append_nil]

theorem weigh_spec (a : Site) (i : ℕ) (p : Piece) (R : List ℕ) :
    let z := target a i p
    ∃ d, weigh (z,R.toArray) = ((z,(R++spots a i p).toArray),d) ∧ d ≤ 99 := by
  let v := p.tokens a.board
  obtain ⟨d₁,e₁,c₁⟩ := visit_spec a i p R v.1
  obtain ⟨d₂,e₂,c₂⟩ := visit_spec a i p (R++[v.1].filter (take a i)) v.2.1
  obtain ⟨d₃,e₃,c₃⟩ := visit_spec a i p
    ((R++[v.1].filter (take a i))++[v.2.1].filter (take a i)) v.2.2.1
  obtain ⟨d₄,e₄,c₄⟩ := visit_spec a i p
    (((R++[v.1].filter (take a i))++[v.2.1].filter (take a i))++[v.2.2.1].filter (take a i)) v.2.2.2
  refine ⟨d₁+(d₂+(d₃+d₄+1)+1)+1,?_,by omega⟩
  dsimp only [target,v] at e₁ e₂ e₃ e₄
  simp only [target,weigh,Cost.bind,e₁,e₂,e₃,e₄]
  simp only [List.append_assoc,← List.filter_append,
    spots,Piece.unpack,List.cons_append,List.nil_append]

end GMP.Search.Wire.Locker

