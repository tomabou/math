import GMP.Time.Search.Core
import GMP.Time.Search.Frozen
import GMP.Time.Search.Miss

/-!
# Freezing directly from the working search state

Exactly the same scalar code handles a completed prefix and a hit
in the middle of a round. The date is supplied by the loop controller.
-/

namespace GMP.Search.Change.Core

open GMP.Graphic GMP.Cost Cuts Names Ordered.Input UMP.HI

def snapshot (z : ℕ × Core) : Run GMP.Search.Frozen.Archive :=
  let q := z.2
  let a := q.data
  GMP.Search.Frozen.freezeRun
    (a.codes,a.slots,(q.sizes,a.rows,a.guide,a.paths),z.1,a.tags,a.book)

theorem snapshot_checked : Checked Bit snapshot := by
  certify_cost [GMP.Search.Frozen.freezeRun_checked]

variable {n m k j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}

theorem Ready.snapshot (a : q.Ready G s t fn) (hs : UMP.Independent G.matrix s)
    (clock : ∀ f : Family (Node n m), f.Sound t → f.Dated (config G.matrix s) t j) :
    let z := Core.snapshot (j,q)
    z.1.rows = q.data.rows ∧ z.1.codes = q.data.codes ∧
      (∃ v : GMP.Search.Frozen.Snapshot G s t j z.1, Lineage G.matrix s t v.code ∧
        Routes.Named z.1.paths t) ∧ z.2 ≤ 25+161*Tree.capacity n m := by
  have h := a.directory
  obtain ⟨f,b⟩ := h.flags.cuts
  obtain ⟨T⟩ := h.chart
  obtain ⟨_,img⟩ := h.group.image
  have good : GMP.Search.Frozen.Frame f (config G.matrix s) t j q.data.tags q.data.book :=
    ⟨h.flags.tags,b,clock f b.sound⟩
  obtain ⟨keep,_,_,row,_⟩ :=
    good.freezeRun hs h.ok T h.group.guide.models h.group.slots q.data.paths q.data.codes
  have dims : q.sizes = (n,m) := congrArg Prod.fst a.header
  dsimp only [Core.snapshot]
  rw [dims]
  obtain ⟨⟨v⟩,price⟩ := GMP.Search.Frozen.freezeRun_spec good hs h.ok T h.sorted
    h.group.guide.models h.group.slots h.physical h.codes img
  have path := congrArg (fun x => x.2.2.2) row
  refine ⟨congrArg (fun x => x.2.1) row,keep,⟨v,?_,?_⟩,price⟩
  · have read := v.stores
    rw [keep] at read
    rw [read.unique h.codes]
    exact a.lineage
  exact Eq.mp (congrArg (fun p => Routes.Named p t) path.symm) h.group.named

theorem Ready.snapshot_hit (a : q.Ready G s t fn) (hs : UMP.Independent G.matrix s)
    (hit : (Reverse.execute G.matrix s (2*m+n) k).1 = .hit t j x y) :
    let z := Core.snapshot (j,q)
    z.1.rows = q.data.rows ∧ z.1.codes = q.data.codes ∧
      (∃ v : GMP.Search.Frozen.Snapshot G s t j z.1, Lineage G.matrix s t v.code ∧
        Routes.Named z.1.paths t) ∧ z.2 ≤ 25+161*Tree.capacity n m :=
  a.snapshot hs (fun _ h => h.moment hs hit)

theorem Ready.snapshot_done (a : q.Ready G s t fn) (hs : UMP.Independent G.matrix s)
    (done : (Reverse.execute G.matrix s (2*m+n) j).1 = .done t) :
    let z := Core.snapshot (j,q)
    z.1.rows = q.data.rows ∧ z.1.codes = q.data.codes ∧
      (∃ v : GMP.Search.Frozen.Snapshot G s t j z.1, Lineage G.matrix s t v.code ∧
        Routes.Named z.1.paths t) ∧ z.2 ≤ 25+161*Tree.capacity n m :=
  a.snapshot hs (fun _ h => (h.missed hs done).1)

end GMP.Search.Change.Core
