import Rank2.Forest.Surface
import Rank2.Forest.BudgetCarry

/-! A common bound for the work after a committed displacement.
All settlement charges depend on the discrete output, including
whether the next pass starts with dense registers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

open Link Stripe

def Scene.atReset (t : Scene m p) (u : ℕ) :=
  match t with
  | .reset _ => u
  | .run _ => 0

namespace Rates

theorem feed_mono (f : Rates) (j : Design m n p) : Monotone (f.feedW j) := by
  intro i l hi
  have hh := f.positive
  have hv := f.basis
  unfold feedW Feeder.work Feeder.raw Feeder.solveW steps width
  gcongr

theorem cost_mono (f : Rates) (j : Design m n p) : Monotone (f.costAt j) := by
  intro i l hi
  unfold costAt getW steps
  gcongr

end Rates

namespace Dues

def charges (f : Rates) (j : Design m n p) (e : Departure s) (t : Scene m p) :=
  let v := e.usage t.Y
  Swing.compareW f j + f.feedW j v + (f.upW j e.size (3*v) +
    Curtain.expense j.single m j.block v v (f.charge j) v v) +
    t.atReset (f.fullW j e.size)

def screen (f : Rates) (j : Design m n p) (_e : Departure s) (t : Scene m p) :=
  let d := drop s.Y t.Y
  m*Challenge.bill j.block (f.charge j) + f.costAt j (8*d) + 4*d*(p*23) +
    t.atReset (m*Challenge.bill p (f.charge j))

def hearing (f : Rates) (j : Design m n p) (e : Departure s) (t : Scene m p) :=
  screen f j e t + charges f j e t

def phase (f : Rates) (j : Design m n p) (e : Departure s) (t : Scene m p) :=
  let v := e.usage t.Y
  (f.feedW j v + f.upW j 0 v) + hearing f j e t

def movement (T : Assets f d m p) (j : Design m n p) (e : Departure s) (t : Scene m p) :=
  firstW f j e + (wakeW T j e + phase f j e t) + t.atReset (replaceW T)

def whole (T : Assets f d m p) (j : Design m n p) (e : Departure s) (t : Scene m p) :=
  3*Meter.price m + movement T j e t

theorem live {D : Swing e} {t : Scene m p} (ht : t.Y = D.Z) :
    Swing.resumeW f j D ≤ charges f j e t := by
  unfold Swing.resumeW Swing.stretchW Swing.renewW Swing.patchW charges
  rw [ht]
  exact (Nat.add_le_add_right
    (Nat.add_le_add_left (f.feed_mono j D.size) _) _).trans (Nat.le_add_right ..)

theorem settled (f : Rates) (j : Design m n p) (e : Departure s) (T : Berth m p) :
    f.fullW j e.size ≤ charges f j e (.reset T) :=
  Nat.le_add_left ..

theorem narrow {t : Scene m p} {N l : ℕ}
    (hc : Draft.Charged m p N (f.charge j) (f.costAt j) (drop s.Y t.Y) l)
    (hn : N ≤ j.block) : l ≤ screen f j e t := by
  obtain ⟨v,hv,_,hl⟩ := hc
  refine hl.trans ((Nat.add_le_add_right
    (Nat.add_le_add ?_ (f.cost_mono j hv)) _).trans (Nat.le_add_right ..))
  unfold Challenge.bill
  gcongr

theorem dense {T : Berth m p} {l : ℕ}
    (hc : Draft.Charged m p p (f.charge j) (f.costAt j) (drop s.Y T.state) l) :
    l ≤ screen f j e (.reset T) := by
  obtain ⟨v,hv,_,hl⟩ := hc
  have ha := f.cost_mono j hv
  change l ≤ m*Challenge.bill j.block (f.charge j) +
    f.costAt j (8*drop s.Y T.state) + 4*drop s.Y T.state*(p*23) +
    m*Challenge.bill p (f.charge j)
  omega

theorem extra {H : Draft.Shape e.flight.ledger} {o : H.draft.Report} {t : Scene m p}
    (ht : t.Y = (Rebuild.land H o).state) :
    secondW f j H + hearing f j e t ≤ phase f j e t := by
  have hc : (extras H).card ≤ e.usage t.Y := by
    rw [ht]
    exact (Nat.le_add_left ..).trans (Link.quota H o)
  exact Nat.add_le_add_right (Nat.add_le_add (f.feed_mono j hc) (Cup.pay_mono hc)) _

theorem core_overflow (T : Assets f d m p) (j : Design m n p) (e : Departure s)
    (U : Berth m p) :
    f.fullW j e.size + replaceW T ≤ movement T j e (.reset U) := by
  have h := settled f j e U
  unfold movement phase hearing
  exact Nat.add_le_add_right (h.trans <| by dsimp;omega) _

theorem overflow (T : Assets f d m p) (j : Design m n p) (e : Departure s)
    (U : Berth m p) :
    f.fullW j e.size + replaceW T ≤ whole T j e (.reset U) :=
  (core_overflow T j e U).trans (Nat.le_add_left ..)

end Dues
end Rank2.Forest.Epoch

