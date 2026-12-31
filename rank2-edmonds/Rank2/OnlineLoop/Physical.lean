import Rank2.OnlineLoop.PassContract
import Rank2.OnlineCache.Lookups

/-! The register shape is rebuilt from the two dynamic index
dictionaries, the current displacement depth and the curtain handle.
Type-valued index arguments are erased. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

open Meso.Delay

def laneWire (d n : ℕ) (g : Guest m p) : Wire :=
  Both
    (Both (Both (Point d) (Both (Point m) (Held m n p g.card.depth))) (Both
    (Both (Mat (Fin p) Unit) (Mat (Fin p) Unit)) (Both (Mat (Line m) Unit) (Mat (Line m) Unit)))) (Both
    (Both (Mat g.lane.spec.I (Line m)) (Both (Mat g.lane.spec.J (Fin p))
      (Mat (Line m) (Line m)))) (Both
    (Both (Mat (Line m) (Fin p))
      (Both (Mat (Fin n) ↥(Cup.main g.lane.spec.Y g.lane.spec.e))
        (Mat (Line m) ↥(Cup.main g.lane.spec.Y g.lane.spec.e)))) (Both
    (Mat (Line m) ↥(Cup.cols g.lane.spec.r)) g.card.cloth)))

theorem laneWire_eq (d n : ℕ) (g : Guest m p) :
    laneWire d n g = g.lane.spec.wire d n := by
  unfold laneWire
  rw [g.card.held,g.card.clothOK]

def packet (n : ℕ) (g : Guest m p) (x : Movement g.lane.spec) : Wire :=
  Both (Point m) (Both (Change m n p x.road.size)
    (Both (Held m n p (g.card.depth+x.road.size)) (Rebuild.Images m)))

theorem packet_eq (n : ℕ) (g : Guest m p) (x : Movement g.lane.spec) :
    packet n g x = x.view.Parcel n := by
  unfold packet
  rw [g.card.held,x.fits.card]
  rfl

def background (g : Guest m p) : Inspect.Background g.lane.spec :=
  ⟨g.card.files.ledger,g.card.column,g.card.rows.fin,g.card.depth,g.card.held⟩

def knownKeys (g : Guest m p) : Inspect.Keys g.lane.spec.I :=
  ⟨g.card.rows.addr,g.card.rows.correct,g.card.rows.listing,g.card.rows.fee⟩

end Rank2.OnlineLoop
