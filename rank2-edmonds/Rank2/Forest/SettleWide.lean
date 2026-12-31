import Rank2.Forest.Settle

/-! When there are too many extra rows, materialize before the
line screen. Keeping the same draft certifies that this dense
read was necessary under the reported account. -/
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


def bypass (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (H : Draft.Shape e.flight.ledger)
    (w : Code A (Expansion.Columns m p)) (l : Code A (Tables n p m)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  (wide r f j he H w l).bind fun o =>
    .send (.reset (Rebuild.land H o)) (repack r l w)

theorem bypassed {l : Code A (Tables n p m)}
    (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hw : Ref g w a y) (hh : Rebuild.Shaped g c M.mid M.right H y)
    (hl : Ref g l a (M.left,M.mid,M.right))
    (hb : j.block < s.spent + 2*e.size + (extras H).card) :
    Flows g (bypass r f j he H w l) a
      (fun T x v => Charged f j g c u h M T x (f.fullW j e.size+v))
      (Draft.peak (f.front j h)) := by
  refine Flows.bind_same (wide_ok hr hc he hw hh hl) ?_
  rintro o a' l' ⟨ho,rfl,hcost⟩
  let T := Rebuild.land H o
  have hd := Dues.dense (e := e) (T := T) (f := f) (j := j) hcost
  have hu : j.block ≤ s.spent + e.usage T.state := by
    have hm : 2*e.size + (extras H).card ≤ e.usage T.state := Link.quota H o
    omega
  have hp := packed hr hl.meets hw hc (hh.paid hc.moved.recorded ho) hu
  refine Flows.weaken (Flows.change hp ?_) (Nat.zero_le _)
  rintro Q x v ⟨⟨hQ,rfl⟩,hv⟩
  have hs := Dues.settled f j e T
  change Scene.Passed _ _ _ _ _ _ _ _ _ ∧ _ ≤ Dues.phase f j e (.reset T)
  refine ⟨hQ,?_⟩
  unfold Dues.phase Dues.hearing
  dsimp
  omega

def skip (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (H : Draft.Shape e.flight.ledger)
    (w : Code A (Expansion.Columns m p)) : Flow A (Scene.wire (m := m) (p := p) d n) :=
  .keep (dense f j r (by omega))
    (bypass (r.pull .fst) f j he H (.seq .fst w) .snd)

def skipH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (f.fullH j h) (Draft.peak (f.front j h))

theorem skipped (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hw : Ref g w a y) (hh : Rebuild.Shaped g c M.mid M.right H y)
    (hb : j.block < s.spent + 2*e.size + (extras H).card) :
    Flows g (skip r f j he H w) a (Charged f j g c u h M)
      (skipH f j h) :=
  Flows.keep (dense_ok (by omega) hr hc)
    (bypassed (hr.pull (Ref.fst ..)) hc he (hw.before _) hh (Ref.snd ..) hb)

end Link
end Rank2.Forest.Epoch

