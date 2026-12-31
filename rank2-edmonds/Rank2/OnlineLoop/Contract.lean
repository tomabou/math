import Rank2.OnlinePhase.Evaluate
import Rank2.UniformForest.Resident

/-! One-step interface for the epoch loop. The continuation is a
runtime function on actual resident data, with the logical scene and
the ideal continuation both erased. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

abbrev Next (next : Tail d n m p) (v b : ℕ) :=
  ∀ z : VisitState m p, FF' (next (viewScene z)) (Option.map State.model) v b

abbrev Pass (T : Assets f d m p) (j : Design m n p) (v w : ℕ) :=
  ∀ (N : Guard (Tail d n m p)) (b : ℕ), Next N.spec v b →
    ∀ z : Guest m p, FF' (Loop.pass z.lane.spec T j N.spec) (Option.map State.model) v (w+b)

def per (m : ℕ) := (m+1)*span m^7

abbrev Gives (c t q : ℕ) :=
  ∀ d m n p (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)), OnlineAssets.Program T.spec c t →
      OnlineSchedule.Blueprint f.spec j.spec c t →
        ∀ v, q*span m ≤ v → Pass T.spec j.spec v (q*per m)

def Given := ∀ c t, ∃ q, Nonempty (Gives c t q)

end Rank2.OnlineLoop
