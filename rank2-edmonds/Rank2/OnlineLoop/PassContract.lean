import Rank2.OnlineLoop.Contract
import Rank2.UniformForest.Proceed
import Rank2.UniformForest.MovementPlay

/-! Inputs for the final part of a pass. The routines are invoked
only after an actual move, with the headers of that move in hand. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

def before (c t : ℕ) := 64*c+1024*t+1048576
def settlementFee (m t : ℕ) :=
  1048576000*(m+1)*Online.limit (m+1)^3 + 1048576*(t+1)
def updateFee (m t : ℕ) := 1048576*(m+t+1)

abbrev Settles :=
  ∀ (d m n p c t N : ℕ) (f : Guard Rates) (j : Guard (Design m n p)) (g : Guard (Lane m p)),
    Resident g.spec → (x : Movement g.spec) → Blueprint f.spec j.spec c t →
    1048576*(Online.limit (m+1)+c+t+1) ≤ N →
    Proceed d x.view f.spec j.spec (before c t) (16*t+1024) N (settlementFee m t)

abbrev Updates :=
  ∀ (d m n p c t N b : ℕ) (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)) (g : Guard (Lane m p))
    (_v : Resident g.spec) (x : Movement g.spec)
    (_a : Program T.spec c t) (_z : Blueprint f.spec j.spec c t)
    (A : Wire) (r : Guard (Link A x.view d n)),
    Inspect.Files r.spec.old c 32 → EC r.spec.parcel c 32 →
    ∀ hi : g.spec.delay ≤ j.spec.block, before c t ≤ N →
    Proceed d x.view f.spec j.spec (before c t) (16*t+1024) N b →
    GF (r.spec.update T.spec j.spec hi) viewScene N (b+updateFee m t)

end Rank2.OnlineLoop
