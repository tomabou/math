import Rank2.Forest.RightTwo

/-! The two options for the final line screen. A full read must use
exactly the same proposal as the thin-panel test would have used,
so that the charge for the requested extra rows stays valid. -/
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
variable {q t : Thin.Choice (Fin p)} {V : Supply e q t K}
    {i : Code A (Supply e q t)} {H : Draft.Shape e.flight.ledger}
    {w : Code A (Expansion.Columns m p)} {y : Expansion.Columns m p K}
    {o : H.draft.Report}


def dial (H : Draft.Shape e.flight.ledger)
    (r : Link A e d n) (w : Code A (Expansion.Columns m p)) : Draft.Families A H.draft :=
  s.tracks.probes e.flight.changes H.draft (Code.get r.live) (Code.get (.seq w .snd))

def thin (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block)
    (H : Draft.Shape e.flight.ledger) (w : Code A (Expansion.Columns m p))
    (i : Code A (Supply e q t)) : Select A H.draft.Report :=
  Draft.hear H ((r.task f j he).switch w) (finalMap e q t)
    (Cup.lookup (finalMap e q t) (.seq i .snd))
    (dial H r w) (r.task f j he).depot

def Verdict (M : Crossing e d n K) (H : Draft.Shape e.flight.ledger)
    (y : Expansion.Columns m p K) (f : Rates) (j : Design m n p)
    (a : A K) (N : ℕ) (o : H.draft.Report) (b : A K) (l : ℕ) :=
  H.draft.Screened M.mid M.right y.1 o ∧ b = a ∧
    Draft.Charged m p N (f.charge j) (f.costAt j) (drop s.Y (Rebuild.land H o).state) l

theorem probe (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hw : Ref g w a y) (hh : Rebuild.Shaped g c M.mid M.right H y) :
    Delivers g (Code.get (.seq w .snd)) a (M.right*Matrix.of y.1) 4 (f.front j h) := by
  have hy := hw.right
  have ht : y.2 = M.right * Matrix.of y.1 := congrArg Prod.snd hh.column.1
  rw [ht] at hy
  exact hy.direct ((hr.opened hc he).images _ hh.column.2)

theorem thin_ok (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y)
    (hh : Rebuild.Shaped g c M.mid M.right H y)
    (hi : Ref g i a V) (hv : Supplied f j g h M H q t V) :
    Flows g (thin r f j he H w i) a
      (Verdict M H y f j a (Fintype.card (Second e q t))) (Draft.peak (f.front j h)) := by
  have hd := hr.opened hc he
  have hs := hc.start.good
  have hz := Tracks.suitable hv.stable hv.normal hv.moved hs.reserve.origin hs.safe.prepared
    hc.compatible hh.loyal hh.ready.correct hc.moved.stable hd.current (probe hr hc he hw hh)
  have hm := hi.right.meets
  rw [hv.packed] at hm
  exact Draft.heard hh.ready (hd.switched hw.meets hh.column) (Cup.reads hm hd.right)
    hz hd.depot

def wide (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (H : Draft.Shape e.flight.ledger)
    (w : Code A (Expansion.Columns m p)) (l : Code A (Tables n p m)) :
    Select A H.draft.Report :=
  Draft.hear H ((r.task f j he).switch w) id (Code.get (.seq (.seq l .snd) .snd))
    (fun _ => Code.get (.seq w .snd)) (r.task f j he).depot

theorem wide_ok {l : Code A (Tables n p m)}
    (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y)
    (hh : Rebuild.Shaped g c M.mid M.right H y)
    (hl : Ref g l a (M.left,M.mid,M.right)) :
    Flows g (wide r f j he H w l) a (Verdict M H y f j a p) (Draft.peak (f.front j h)) := by
  have hd := hr.opened hc he
  have hz : H.draft.Suitable g (f.front j h) (fun _ => Code.get (.seq w .snd)) a
      M.right id := fun r _ => ⟨_,probe hr hc he hw hh,
      fun j hj => hh.ready.correct.live j (H.draft.legal.graph.partition.inside r _ hj),
      RankPanel.full _ _ _⟩
  have hf := Draft.heard hh.ready (hd.switched hw.meets hh.column)
    (e := id) (hl.right.right.direct hd.right) hz hd.depot
  rw [Fintype.card_fin] at hf
  exact hf

end Link
end Rank2.Forest.Epoch

