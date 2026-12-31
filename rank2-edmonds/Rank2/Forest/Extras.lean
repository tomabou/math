import Rank2.Forest.WakePost

/-! Second terminal update. The draft suffices to select the rows
of the interval's original table. The number of extra rows is
bounded by the changes and any eventual decrease. -/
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
variable {q t : Thin.Choice (Fin p)} {y : Top e q K}
    {z : Code A (Top e q)} {H : Draft.Shape e.flight.ledger}


abbrev extras (H : Draft.Shape e.flight.ledger) :=
  s.tracks.extra e.flight.changes H.draft

abbrev oldRows (M : Crossing e d n K) (H : Draft.Shape e.flight.ledger) :=
  M.spool.R₀.submatrix (Terminals.seats s.tracks e.flight.changes H.draft) id

def oldAt (r : Link A e d n) (H : Draft.Shape e.flight.ledger) :
    Bank A ↥(extras H) (Fin p) :=
  fun i j => Code.get r.old.baseR (Terminals.seats s.tracks e.flight.changes H.draft i) j

def feedMore (f : Rates) (j : Design m n p) (r : Link A e d n)
    (H : Draft.Shape e.flight.ledger) (z : Code A (Top e q)) :
    Flow A (Extended (First e q) (Fin p)) :=
  f.fill j (entry e q) (Code.get (.seq z .fst)) (oldAt r H)

abbrev Second (e : Departure s) (q t : Thin.Choice (Fin p)) := First e q ⊕ Fin t.1

def finalMap (e : Departure s) (q t : Thin.Choice (Fin p)) : Second e q t → Fin p :=
  Sum.elim (entry e q) t.2

abbrev Extra (f : Rates) (j : Design m n p) (g : Gauge K) (h : ℕ)
    (M : Crossing e d n K) (H : Draft.Shape e.flight.ledger) (y : Top e q K)
    (t : Thin.Choice (Fin p)) (V : Mat (Second e q t) (Fin p) K) :=
  Enlarged g (f.rows j h) (entry e q) (Matrix.of y.1) (oldRows M H) t (Matrix.of V)

omit [DecidableEq K] in
theorem firstSmall (hy : FirstReady f j g h M q y) :
    Small g (f.pivots j h) (Matrix.of y.1) := by
  have hi := Fintype.card_le_of_injective _ hy.insert.normal.injective
  have hp := j.right
  rw [Fintype.card_fin] at hi
  exact (hy.insert.source.small hy.insert.normal
    (show Fintype.card (s.J ⊕ Fin q.1) ≤ 8*width m by omega)
    (by rw [Fintype.card_fin];omega)).mono (Nat.le_add_left ..)

theorem fedMore (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (hy : FirstReady f j g h M q y) (hz : Ref g z a y)
    (hb : s.spent + 2*e.size + (extras H).card ≤ j.block) :
    Arrives g (feedMore f j r H z) a (Extra f j g h M H y)
      (f.feedW j (extras H).card) (f.feedH j h) := by
  have hi := hy.bound
  have hp := j.right
  have hd : Delivers g (oldAt r H) a (oldRows M H) 4 (f.rows j h) :=
    (hr.old.baseR.direct hc.start.good.right).rows _ _
  rw [← Fintype.card_coe]
  refine Rates.filled (w := 4) (by omega) (by rw [Fintype.card_fin];omega)
    (by rw [Fintype.card_coe];omega) (hz.left.direct (firstSmall hy))
    (hd.weaken le_rfl ?_) (by decide) hy.insert.normal hy.insert.source hd.small
  have := f.rows_pivots j h
  omega

theorem quota (H : Draft.Shape e.flight.ledger) (w : H.draft.Report) :
    2*e.size + (extras H).card ≤ e.usage (Rebuild.land H w).state := by
  have hi : (extras H).card ≤ e.flight.changes.card + 2*drop s.Y (Rebuild.land H w).state :=
    s.tracks.extra_le e.flight.changes w H.a
  unfold Departure.usage
  omega

end Link
end Rank2.Forest.Epoch

