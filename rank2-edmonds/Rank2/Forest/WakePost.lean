import Rank2.Forest.RightOne

/-! Activation after a displacement. Testing only the new terminal
panel is exact because the remaining rows were zero beforehand. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

namespace Link
variable {q : Thin.Choice (Fin p)} {y : Top e q K}

def unfoldTop (r : Link A e d n) (T : Assets f d m p) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (q : Thin.Choice (Fin p)) (z : Code A (Top e q)) :
    Flow A (fun _ : Draft.Shape e.flight.ledger => Expansion.Columns m p) :=
  Rebuild.shape T.wake e.flight.ledger (r.task f j he)
    s.berth.pins (entry e q) (Cup.lookup (entry e q) (.seq z .snd))

def wakeW (T : Assets f d m p) (j : Design m n p) (e : Departure s) :=
  Rebuild.shapeW e.flight.ledger j.block (f.charge j) T.refill (f.costAt j)

def wakeH (f : Rates) (j : Design m n p) (c h : ℕ) :=
  Rebuild.shapeH f.avoidP f.apartP m j.block c (f.front j h)

theorem unfolds {z : Code A (Top e q)} (T : Assets f d m p)
    (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hb : s.spent + 2*e.size ≤ j.block)
    (hy : FirstReady f j g h M q y) (hz : Ref g z a y) :
    Arrives g (r.unfoldTop T j he q z) a (Rebuild.Shaped g c M.mid M.right)
      (wakeW T j e) (wakeH f j c h) := by
  have ht := hy.bound.trans hb
  have hi : Panel s.Y.forest.active M.right (Rebuild.map (entry e q)) := by
    intro i h h'
    obtain ⟨j,v,hv⟩ := (hy.interim hc).panel hy.insert.normal
      hc.start.good.safe.prepared i h h'
    let t := (Fintype.equivFin _).symm v
    exact ⟨j,(Rebuild.schedule (entry e q)).symm t,by
      simpa [t,Rebuild.map,entry] using hv⟩
  have hw := hz.right.meets
  rw [hy.packed] at hw
  have hs := Rebuild.shaped T.awake (hr.opened hc he) hc.compatible
    hc.start.good.safe.probe hc.moved.recorded hy.insert.normal.injective hi hc.pins
    (fun _ h => h) (Cup.reads hw (hc.current.right.mono (f.table_front j h)))
  refine hs.weaken ?_ ?_
  · unfold wakeW Rebuild.shapeW Rebuild.wakeW Expansion.work Expansion.freshW
      Expansion.additionW Activation.moveW Activation.prepareWork matCost width
    gcongr
  · unfold wakeH Rebuild.shapeH Expansion.peak Expansion.freshH
      Activation.moveH Activation.prepareHeight Expansion.additionH Expansion.mulH
    gcongr <;> apply eval_mono <;> gcongr

end Link
end Rank2.Forest.Epoch

