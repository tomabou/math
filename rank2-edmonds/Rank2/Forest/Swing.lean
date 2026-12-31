import Rank2.Forest.LineCheck

/-! Logical records of a successful screen. The corresponding
control labels are independent of scalar values. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

open Link
variable {q t : Thin.Choice (Fin p)} {V : Supply e q t K}
    {y : Expansion.Columns m p K}


structure Swing (e : Departure s) where
  H : Draft.Shape e.flight.ledger
  o : H.draft.Report
  loyal : H.draft.Loyal

namespace Swing
variable {D : Swing e}

abbrev berth (D : Swing e) := Rebuild.land D.H D.o

abbrev Z (D : Swing e) := D.berth.state

abbrev home (D : Swing e) : s.Y.nodes → D.Z.nodes := D.H.draft.home

def tracks (D : Swing e) := s.tracks.evolve e.flight.changes D.loyal D.o D.H.a

def spent (D : Swing e) := s.spent + e.usage D.Z

theorem extra (D : Swing e) :
    s.spent + 2*e.size + (extras D.H).card ≤ D.spent := by
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Link.quota D.H D.o) _

structure Valid (g : Gauge K) (c : ℕ) (M : Crossing e d n K)
    (D : Swing e) (y : Expansion.Columns m p K) : Prop where
  shaped : Rebuild.Shaped g c M.mid M.right D.H y
  screen : D.H.draft.Screened M.mid M.right y.1 D.o

theorem Valid.paid (hD : Valid g c M D y) (hc : M.Correct f j g c u h) :
    D.berth.Paid e.flight.ledger g c M.mid M.right y :=
  hD.shaped.paid hc.moved.recorded hD.screen

theorem Valid.bond (hD : Valid g c M D y) (hc : M.Correct f j g c u h) :
    Bond (Z := D.Z) D.home e.flight.changes M.C M.mid (M.R*M.v) (M.right*Matrix.of y.1) :=
  hD.shaped.bond hc.moved hc.compatible hD.screen

abbrev Incoming (D : Swing e) :=
  Contribution.Rows e.size s.tracks (Z := D.Z) D.home e.flight.changes

theorem size (D : Swing e) : Fintype.card D.Incoming ≤ e.usage D.Z :=
  Contribution.bound (Draft.account D.o D.H.a) e.size s.tracks e.flight.changes

def rows (D : Swing e) (M : Crossing e d n K) (y : Expansion.Columns m p K) :
    Matrix D.Incoming (Line m) K :=
  Contribution.table (Z := D.Z) s.tracks D.home e.flight.changes M.spool.old
    M.C M.mid (M.R*M.v) (M.right*Matrix.of y.1) (Matrix.of M.factor.2.2.1)

abbrev Stretched (f : Rates) (j : Design m n p) (g : Gauge K) (h : ℕ)
    (M : Crossing e d n K) (D : Swing e) (y : Expansion.Columns m p K)
    (l : Thin.Choice (Line m)) (U : Extended s.I (Line m) l K) :=
  Enlarged g (f.rows j h) s.e M.spool.U (D.rows M y) l (Matrix.of U)

variable {l : Thin.Choice (Line m)} {U : Extended s.I (Line m) l K}

theorem reserved (hD : Valid g c M D y) (hc : M.Correct f j g c u h)
    (hU : Stretched f j g h M D y l U) :
    Reserve D.tracks s.book M.spool.C₀ M.spool.R₀ M.mid M.right y.1 M.earlier M.left
      (Matrix.of U) (Sum.elim s.e l.2) := by
  have hs := hc.start.good
  have hn := (hD.paid hc).safe
  have hb := hD.bond hc
  have hl := D.loyal.holds D.o D.H.a
  have hw := Contribution.shift hc.motion.applied
  have ha := hs.reserve.aligned.next hb hn.prepared.valid.live hl
  have ht := Contribution.extend hs.reserve.space hb hl hU.kept
    hs.safe.canonical hn.canonical hs.safe.prepared.valid hn.prepared.valid
    hw.1 hw.2.1 hU.incoming
  exact ⟨hs.reserve.origin,hs.reserve.archive,hc.saved,ha,ht,hU.normal⟩

end Swing
end Rank2.Forest.Epoch

