import Rank2.Forest.Material

/-! An oversized shift closes its interval before any new pivots
are computed. Reconstruct everything from the materialized tables
and the journal. -/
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

def raw (r : Link A e d n) (q : Code A (Tables n p m)) :
    Code A (Rebuild.Input d m p) :=
  .pair r.old.grid (.pair r.center (.pair (.seq (.seq q .snd) .fst)
    (.pair (.seq (.seq q .snd) .snd) (.pair r.old.probe r.old.earlier))))

theorem raw_ok {q : Code A (Tables n p m)} (hr : r.Reads g a M)
    (hq : Ref g q a (M.left,M.mid,M.right)) :
    Ref g (raw r q) a (Rebuild.input M.z M.y M.mid M.right M.v M.earlier) :=
  hr.old.grid.pair (hr.center.pair (hq.right.left.pair
    (hq.right.right.pair (hr.old.probe.pair hr.old.earlier))))

def replace (T : Assets f d m p) (r : Link A e d n) (q : Code A (Tables n p m)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  (Flow.after (raw r q) (Rebuild.boundary T.wake e.flight.ledger)).retain.bind fun B =>
    .send (.reset B) (repack (r.pull .fst) (.seq .fst q) .snd)

def replaceW (T : Assets f d m p) := Rebuild.boundaryW m p T.refill

def replaceH (f : Rates) (m p c h : ℕ) := Rebuild.boundaryH f.avoidP f.apartP m p c h

def Closed (f : Rates) (j : Design m n p) (g : Gauge K) (c u h : ℕ) (M : Crossing e d n K)
    (t : Scene m p) (y : Scene.wire d n t K) :=
  Scene.Passed f j g c u h M t y ∧ ∃ B, t = .reset B

theorem replaced (T : Assets f d m p) {q : Code A (Tables n p m)}
    (hr : r.Reads g a M) (hq : Ref g q a (M.left,M.mid,M.right))
    (hc : M.Correct f j g c u h) (hu : j.block < s.spent+2*e.size) :
    Arrives g (replace T r q) a (Closed f j g c u h M)
      (replaceW T) (replaceH f m p c h) := by
  have hp := hc.profile
  have he := Rebuild.boundary_ok T.awake j.right hp.cover hp.alphabet
    (hp.point.mono hp.bound) hp.dense.core hp.dense.right
    hc.start.good.safe.probe (hc.start.good.probe.mono hp.cover)
    hc.compatible hc.moved.recorded
  have hb := (raw_ok hr hq).enter he
  refine Arrives.bind_right (v := 0) (b := 0) hb.retain le_rfl
    (max_eq_left (Nat.zero_le _)).le ?_
  rintro B ⟨a',y⟩ ⟨ha,hy⟩
  change a' = a at ha
  subst a'
  exact (packed (hr.pull (Ref.fst (B := Expansion.Columns m p) g a y))
    (hq.before _).meets (Ref.snd ..) hc hy (by unfold Departure.usage;omega)).change
    fun _ _ H => ⟨H.1,_,H.2⟩

def overflow (j : Design m n p) (T : Assets f d m p) (r : Link A e d n)
    (hb : s.delay ≤ j.block) : Flow A (Scene.wire (m := m) (p := p) d n) :=
  .keep (dense f j r hb) (replace T (r.pull .fst) .snd)

theorem overflow_ok (T : Assets f d m p)
    (hb : s.delay ≤ j.block) (hr : r.Reads g a M)
    (hc : M.Correct f j g c u h) (hu : j.block < s.spent+2*e.size) :
    Arrives g (overflow j T r hb) a (Closed f j g c u h M)
      (f.fullW j e.size + replaceW T) (max (f.fullH j h) (replaceH f m p c h)) :=
  Arrives.keep (dense_ok hb hr hc)
    (replaced T (hr.pull (Ref.fst ..)) (Ref.snd ..) hc hu)

end Link
end Rank2.Forest.Epoch
