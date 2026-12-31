import Rank2.Forest.ColumnFrames
import Rank2.Forest.CanvasPatch

/-! The newly selected column labels determine the array shape. For
each requested cell, test both the old component membership and the
presence of the old column before deciding between update and fetch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Canvas
open Space ColumnSheet Internal Charge

variable {m p h w t : ℕ} {I T J K : Type} [Fintype I] [Fintype T] [Fintype J]
    [Field K] [DecidableEq K]
    {A D D' : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {l : Stands D Y e} {u : Stands D' Z (Sum.elim e q)} {r : Renovate Y Z e q}
    {g : Gauge K} {x : A K} {C M : Mid m K} {b : Display A Y}
    {L : Matrix (Line m) J K} {R : Matrix J (Line m) K}
    {a : Bank A (Line m) J} {c : Bank A J (Line m)}
    {y : Bank A (Line m) (Line m)}

def former (W : Layout Y) : Option Y.nodes → Finset (Line m)
  | none => ∅
  | some j => W j

def location (W : Layout Y) (j : Y.nodes) :=
  rectangle (Y.forest.set j) (W j)

abbrev Packed (W : Layout Y) := Table (Σ j, ↥(location W j)) Scalar

def reveal (W : Layout Y) (p : Code A (Packed W)) : Display A Y
  | none => fun _ _ => .lit false
  | some j => fun i t =>
    if ht : (i,t) ∈ location W j then .atIdx p ⟨j,⟨(i,t),ht⟩⟩ else .lit false

def hasCell (W : Layout Y) (o : Option Y.nodes) (i : Site m) : Code A Flag :=
  .cond (.flag (Y.portion o i.1.1)) (.flag (decide (i.2 ∈ former W o))) (.flag false)

theorem hasCell_ok (g : Gauge K) (x : A K) (l : Stands D Y e)
    (o : Option Y.nodes) (i : Site m) :
    Meets ((hasCell (sheet l) o i).run (height g) x) (decide (i ∈ region l o)) 3 0 := by
  have he : decide (i ∈ region l o) =
      (if Y.portion o i.1.1 then decide (i.2 ∈ former (sheet l) o) else false) := by
    apply Bool.eq_iff_iff.mpr
    cases o with
    | none => simp [Memory.portion]
    | some j =>
      cases hh : Y.portion (some j) i.1.1 <;>
        simp [region,rectangle,in_lines,former,sheet,hh]
      exact ⟨decide_eq_true,of_decide_eq_true⟩
  rw [he]
  exact Bfs.Device.choose_ok (a:=1) (b:=1) (c:=1)
    ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩

def selectedCell (W : Layout Y) (o : Option Y.nodes) (b : Display A Y)
    (a : Bank A (Line m) J) (c : Bank A J (Line m)) (y : Bank A (Line m) (Line m))
    (i : Site m) : Code A Scalar :=
  .cond (hasCell W o i) (.add (b o i.1 i.2) (Bank.mul a c i.1 i.2)) (y i.1 i.2)

def refresh (W : Layout Y) (U : Layout Z) (o : Z.nodes → Option Y.nodes) (b : Display A Y)
    (a : Bank A (Line m) J) (c : Bank A J (Line m)) (y : Bank A (Line m) (Line m)) :
    Code A (Packed U) :=
  .tab fun z => selectedCell W (o z.1) b a c y z.2.val

omit [Fintype T] in
theorem cell_selected (r : Renovate Y Z e q)
    (hb : Shows g b x l C h)
    (ha : Delivers g a x L 4 h) (hc : Delivers g c x R 4 h)
    (hy : Delivers g y x M w h) (hm : M = C+L*R) (j : Z.nodes) (i : Site m) :
    Meets ((selectedCell (sheet l) (r.source j) b a c y i).run (height g) x)
      (M i.1 i.2) (4+(if i ∈ region l (r.source j) then cellCost (Fintype.card J) else w))
      (cellPeak (Fintype.card J) h) := by
  refine (cond_meets (b':=cellPeak (Fintype.card J) h) (hasCell_ok g x l (r.source j) i)
    (w':=if i ∈ region l (r.source j) then cellCost (Fintype.card J) else w)
    ?_).weaken (by omega) (max_le (Nat.zero_le _) le_rfl)
  simp only [decide_eq_true_eq]
  exact cell_meets r hb ha hc hy hm j i

end Canvas
end Rank2.Forest
