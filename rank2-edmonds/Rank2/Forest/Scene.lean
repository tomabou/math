import Rank2.Forest.LinkStep

/-! A complete interval boundary and a partially spent interval
use different register layouts. A boundary charges one block of
work, whereas continuation charges just its accumulated size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

inductive Scene (m p : ℕ)
  | reset (B : Berth m p)
  | run (s : Lane m p)

namespace Scene
variable {t : Scene m p} {x : Fin m → K} {z : Fin d → K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}

abbrev wire (d n : ℕ) : Scene m p → Wire
  | reset _ => Start.Input d m n p
  | run s => s.wire d n

def Y : Scene m p → Memory m p
  | reset B => B.state
  | run s => s.Y

def load (j : Design m n p) : Scene m p → ℕ
  | reset _ => j.block
  | run s => s.spent

def Ready (f : Rates) (j : Design m n p) (g : Gauge K) (c u h : ℕ)
    (z : Fin d → K) (x : Fin m → K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K) :
    ∀ t : Scene m p, wire d n t K → Prop
  | reset B,a => Profile g c u h z x L C R ∧
      ∃ v, B.Safe g c C R v ∧ a = Start.input z x L C R v
  | run s,a => ∃ v l, Sitting f j s g c u h z x L C R v l ∧
      a = pack s z x L C R v l

structure Paid (j : Design m n p) (e : Departure s) (t : Scene m p) : Prop where
  active : Inside s.Y.forest.active t.Y.forest.active
  decreases : t.Y.potential ≤ s.Y.potential
  progress : e.flight.ledger.size ≤ drop s.Y t.Y
  budget : load j t ≤ s.spent + 200000*drop s.Y t.Y

structure Passed (f : Rates) (j : Design m n p) (g : Gauge K) (c u h : ℕ)
    (M : Crossing e d n K) (t : Scene m p) (a : wire d n t K) : Prop where
  paid : Paid j e t
  ready : Ready f j g c u h M.z M.y M.left M.mid M.right t a

end Scene

namespace Departure

def usage (e : Departure s) (Z : Memory m p) :=
  2*e.size + 3*e.flight.changes.card + 13*drop s.Y Z

theorem size_le (e : Departure s) : e.size ≤ m := Charge.count_le _

theorem charge (he : M.Correct f j g c u h) {Z : Memory m p}
    (hz : e.flight.ledger.size ≤ drop s.Y Z) : e.usage Z ≤ 200000*drop s.Y Z := by
  have hc := he.valid.paid
  have hf := he.valid.few
  have hs : e.size ≤ e.flight.scale := he.valid.narrow
  unfold usage
  omega

theorem paid {T : Berth m p} {a : Expansion.Columns m p K}
    (he : M.Correct f j g c u h)
    (ht : T.Paid e.flight.ledger g c M.mid M.right a)
    (hb : j.block ≤ s.spent + e.usage T.state) :
    Scene.Passed f j g c u h M (.reset T) (Start.input M.z M.y M.left M.mid M.right a.1) :=
  ⟨⟨ht.inside,ht.decreases,ht.size,
    hb.trans (Nat.add_le_add_left (charge he ht.size) _)⟩,he.profile,_,ht.safe,rfl⟩

theorem exposed {T : Berth m p} {a : Expansion.Columns m p K}
    (he : M.Correct f j g c u h)
    (ht : T.Paid e.flight.ledger g c M.mid M.right a)
    (hb : j.block ≤ s.spent + e.usage T.state) :
    Scene.Passed f j g c u h M (.reset T) (M.z,M.y,(M.left,M.mid,M.right),a) := by
  have hx := paid he ht hb
  have hu := ht.current.1
  exact (congrArg (fun y => Scene.Passed f j g c u h M (.reset T)
    (M.z,M.y,(M.left,M.mid,M.right),y)) hu).mpr hx

end Departure
end Rank2.Forest.Epoch
