import GMP.Panels.Delta.Initial
import GMP.Near.Fixed.Tables

/-!
# Independent arrays for the two orientations and the common terrain

The graph, membership bits and row table remain available in the
original office. All three copies here are filled cell by cell.
-/

namespace GMP.Terrain

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Fixed

abbrev Raw := Array Tree.Row × Outer.Board
abbrev Copies := Array Tree.Row × Array ℕ × Array Bool

variable {W : Type}

def raw (z : Shelf.Office W) := z.1.2.1.1.2.1.1
def graph (z : Shelf.Office W) := z.2.1.1
def mask (z : Shelf.Office W) := z.2.1.2.2.1

def copies (z : Shelf.Office W) : Run Copies :=
  Near.Fixed.both (fun x => Kernel.duplicate Tree.blank (raw x))
    (Near.Fixed.both (fun x => Kernel.duplicate 0 (graph x).2)
      (fun x => Kernel.duplicate false (mask x))) z

def copy (z : Shelf.Office W) : Run (Shelf.Office W × Raw) :=
  let y := copies z
  ((z,y.1.1,((graph z).1,y.1.2.1),y.1.2.2),y.2)

theorem copies_checked :
    Checked Bit (fun z : Shelf.Office W => keep z (copies z)) := by
  unfold copies
  refine checkedBoth ?_ (checkedBoth ?_ ?_)
  · exact Kernel.duplicate_checked _ (by unfold raw; certify_cost) (by certify_cost)
  · exact Kernel.duplicate_checked _ (by unfold graph; certify_cost) .index
  · exact Kernel.duplicate_checked _ (by unfold mask; certify_cost) .bit

theorem copy_checked : Checked Bit (copy (W := W)) := by
  have out : Move Bit (fun z : Shelf.Office W × Copies =>
      (z.1,z.2.1,((graph z.1).1,z.2.2.1),z.2.2.2)) := by
    unfold graph
    certify_cost
  exact .output copies_checked out

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) (L : Trail.Library) (w : W)
  (v : Tour.History.Data) (U : Shelf.FixedStore) (cmd : Kernel.Params)

theorem copy_spec :
    let z := Delta.opening h L w v U cmd true
    (copy z).1 = (z,a.rows,Tree.board G s) ∧
      (copy z).2 ≤ 19+8*Tree.capacity n m+40*m := by
  let z := Delta.opening h L w v U cmd true
  have rows : raw z = a.rows := rfl
  have inp : graph z = GMP.encode G := rfl
  have sel : mask z = GMP.mask s := rfl
  obtain ⟨l,cl⟩ := Kernel.duplicate_spec Tree.blank a.rows
  obtain ⟨r,cr⟩ := Kernel.duplicate_spec 0 (GMP.encode G).2
  obtain ⟨b,cb⟩ := Kernel.duplicate_spec false (GMP.mask s)
  rw [h.chart.size] at cl
  rw [GMP.size_mask] at cb
  rw [show (GMP.encode G).2.size = 4*m from Reduction.ArrayCode.encode_size G] at cr
  change (copy z).1 = _ ∧ (copy z).2 ≤ _
  simp only [copy,copies,Near.Fixed.both,Cost.bind,rows,inp,sel,ret,l,r,b]
  exact ⟨rfl,by omega⟩

end GMP.Terrain
