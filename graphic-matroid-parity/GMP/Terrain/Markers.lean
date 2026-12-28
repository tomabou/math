import GMP.Near.Markers.Price
import GMP.Panels.Delta.Initial

/-!
# Temporary transfer of the shell library

Only the library moves into the marker builder. Its returned value
is used to reconstruct the input office.
-/

namespace GMP.Terrain

open GMP.Cost GMP.Near GMP.Panels GMP.Search GMP.Search.Ordered.Input

abbrev Rest (W : Type) :=
  (Shelf.FixedStore × ((Shelf.Counts × (Array Tree.Row × Tour.Points) × Array Shell.Meta) × W) ×
    Shelf.Warm) × Shelf.Installed

variable {W : Type}

def take (z : Shelf.Office W) : Rest W × Markers.Batch :=
  let x := z.1.2.1.1
  (((z.1.1,((x.1,x.2.1,x.2.2.2),z.1.2.1.2),z.1.2.2),z.2),
    z.2.1.2.2.2.round,x.2.2.1)

def give (p : Rest W × Markers.Batch × Markers.Table) : Shelf.Office W × Markers.Table :=
  let z := p.1
  let x := z.1.2.1.1
  (((z.1.1,((x.1,x.2.1,p.2.1.2,x.2.2),z.1.2.1.2),z.1.2.2),z.2),p.2.2)

def mark (z : Shelf.Office W) : Run (Shelf.Office W × Markers.Table) :=
  let r := frame Markers.mount (take z)
  (give r.1,r.2)

theorem take_move : Move Bit (take (W := W)) := by
  unfold take
  certify_cost

theorem give_move : Move Bit (give (W := W)) := by
  unfold give
  certify_cost

theorem mark_checked : Checked Bit (mark (W := W)) :=
  .output (.input take_move (.frame Markers.checkedMount)) give_move

variable {n m k c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {w : W}
  {v : Tour.History.Data} {U : Shelf.FixedStore} {cmd : Kernel.Params}

theorem mark_spec : ∃ C : ℕ, ∀ {W : Type} {n m k} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L : Trail.Library} {w : W}
    {v : Tour.History.Data} {U : Shelf.FixedStore} {cmd : Kernel.Params},
    Trail.Valid h L →
    let z := Delta.opening h L w v U cmd true
    let p := mark z
    p.1.1 = z ∧ (∃ R, FrozenChart.Boundary.Prepared h R L p.1.2) ∧
      p.2 ≤ C*(1+Time.width (Tree.capacity n m))*(Tree.capacity n m+k+1) := by
  obtain ⟨C,ok⟩ := FrozenChart.Boundary.setup
  refine ⟨C,?_⟩
  intro W n m k G s t a h L w v U cmd lib
  obtain ⟨same,ready,price⟩ := ok lib
  have len : (take (Delta.opening h L w v U cmd true)).2 = (k,L) :=
    Prod.ext h.round rfl
  simp only [mark,frame,len,give,same]
  exact ⟨rfl,ready,price⟩

end GMP.Terrain
