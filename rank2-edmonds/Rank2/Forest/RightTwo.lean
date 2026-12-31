import Rank2.Forest.Extras

/-! The second extension and splice. There is no displacement
between the two reads of the terminal cache. -/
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


abbrev Supply (e : Departure s) (q t : Thin.Choice (Fin p)) :=
  Both (Mat (Second e q t) (Fin p)) (Cup.Terminal m (finalMap e q t))

def more (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (z : Code A (Top e q)) (t : Thin.Choice (Fin p)) :
    Code A (Cup.Terminal m (finalMap e q t)) :=
  .seq (.pair r.held (.seq z .snd))
    (OnlineCache.append (f.device j _ he) (entry e q) (finalMap e q t))

theorem more_ok (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hy : FirstReady f j g h M q y) (hz : Ref g z a y)
    (hb : Fintype.card (Second e q t) ≤ j.block) (hn : t.1 ≤ (extras H).card) :
    Meets ((more r f j he z t).run (height g) a) (Cup.packRight (finalMap e q t) M.right)
      (f.upW j 0 (extras H).card) (f.front j h) := by
  have hd := OnlineCache.append_ok (e := entry e q) (r := finalMap e q t)
    j.room (by unfold Second at hb; rw [Fintype.card_sum] at hb; omega) (by omega) (hc.service he)
  have hw := hz.right
  rw [hy.packed] at hw
  have ht := (hr.held.pair hw).use hd
  exact ht.weaken (Cup.pay_mono ((Cup.grows (entry e q) t.2).trans (by simpa using hn)))
    (max_le (f.table_front ..) (f.read_front ..))

def upMore (f : Rates) (j : Design m n p) (r : Link A e d n)
    (he : s.delay+e.size ≤ j.block) (H : Draft.Shape e.flight.ledger)
    (z : Code A (Top e q)) : Flow A (Supply e q) :=
  (feedMore f j r H z).retain.bind fun t =>
    .send t (.pair .snd (.seq .fst (more r f j he z t)))

structure Supplied (f : Rates) (j : Design m n p) (g : Gauge K) (h : ℕ)
    (M : Crossing e d n K) (H : Draft.Shape e.flight.ledger)
    (q t : Thin.Choice (Fin p)) (V : Supply e q t K) : Prop where
  bound : Fintype.card (Second e q t) ≤ s.spent + 2*e.size + (extras H).card
  normal : Reduced (finalMap e q t) (Matrix.of V.1)
  source : Source g (f.rows j h) (Matrix.of V.1)
  stable : Terminals s.origin (s.tracks.paid e.flight.changes H.draft) M.spool.R₀ M.right
    (Matrix.of V.1)
  moved : Spans (Matrix.of V.1) (M.right-M.R)
  packed : V.2 = Cup.packRight (finalMap e q t) M.right

def secondW (f : Rates) (j : Design m n p) (H : Draft.Shape e.flight.ledger) :=
  f.feedW j (extras H).card + f.upW j 0 (extras H).card

def secondH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (f.feedH j h) (f.front j h)

theorem upMore_ok (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hy : FirstReady f j g h M q y) (hz : Ref g z a y)
    (hb : s.spent + 2*e.size + (extras H).card ≤ j.block) :
    Arrives g (upMore f j r he H z) a (Supplied f j g h M H q)
      (secondW f j H) (secondH f j h) := by
  refine Arrives.bind (fedMore hr hc hy hz hb).retain ?_
  rintro t ⟨x,V⟩ ⟨hx,hV⟩
  change x = a at hx
  subst x
  have hn : t.1 ≤ (extras H).card := hV.bound.trans (Fintype.card_coe _).le
  have hu : Fintype.card (Second e q t) ≤ s.spent+2*e.size+(extras H).card := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add hy.bound hn
  have hs := more_ok hr hc he hy hz (hu.trans hb) hn
  have hv := (Ref.fst (B := Mat (Second e q t) (Fin p)) g a V).use hs
  have hw := pair_meets (Ref.snd (B := Mat (Second e q t) (Fin p)) g a V).meets hv
  have hf := (hy.interim hc).finish (S := e.flight.changes) (P := H.draft) hV
  exact Arrives.send (hw.weaken (zero_add _).le (max_eq_right (Nat.zero_le _)).le)
    ⟨hu,hV.normal,hV.source,hf.1,hf.2,rfl⟩

end Link
end Rank2.Forest.Epoch

