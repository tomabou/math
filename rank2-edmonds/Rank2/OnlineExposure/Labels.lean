import Rank2.OnlineExposure.Binary
import Rank2.OnlineExposure.DenseRead

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Audit.Dispatch
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


theorem depth_pos (m : ℕ) : 0 < depth m :=
  Nat.mul_pos (Bridge.frames_pos _) (by decide)

namespace Route

def index (o : Fin m) := position o (depth m) (depth_ok m).le
def count (m : ℕ) := position (⟨0,by omega⟩ : Fin (m+1)) (depth m) (depth_ok m)
def pairAt (o : Fin m) := (index o).pair (index o)

noncomputable def mask (I : Type) [Fintype I] [DecidableEq I] :
    Route (Table I Flag) (I → Bool) := bit.vector I false (fun _ => rfl)

noncomputable def values (o : Fin m) (n : ℕ) :
    Route (Table (Fin n) (AddrV m)) (Fin n → Fin m) :=
  (index o).vector (Fin n) o (fun _ => rfl)

noncomputable def graft (o : Fin m) :=
  (values o m).pair (mask (Fin m))
noncomputable def trail (o : Fin m) :=
  (count m).pair ((index o).pair (values o (m+1)))

end Route

namespace Reader

def index (o : Fin m) : Reader (Route.index o) where
  get x := Run.step x 8
  ok := (position o (depth m) (depth_ok m).le (depth_pos m)).ok

def count (m : ℕ) : Reader (Route.count m) where
  get x := Run.step x 8
  ok := (position (⟨0,by omega⟩ : Fin (m+1)) (depth m) (depth_ok m) (depth_pos m)).ok

def pairAt (o : Fin m) : Reader (Route.pairAt o) :=
  (index o).pair (index o)

@[macro_inline] def mask (I : Type) [Fintype I] [DecidableEq I] [Numbered I]
    (hi : 0 < Fintype.card I) : Reader (Route.mask I) :=
  vector (r:=Route.bit) false (fun _ => rfl) (by decide) hi

def values (o : Fin m) (n : ℕ) (hn : 0 < n) : Reader (Route.values o n) :=
  vector (r:=Route.index o) o (fun _ => rfl)
    (Nat.mul_pos (depth_pos _) (by decide)) (by simpa)

def parent (o : Fin m) : Reader (Route.values o m) :=
  values o m (Nat.zero_lt_of_lt o.isLt)

def graft (o : Fin m) : Reader (Route.graft o) :=
  (parent o).pair (mask (Fin m) (by simpa using Nat.zero_lt_of_lt o.isLt))

def trail (o : Fin m) : Reader (Route.trail o) :=
  (count m).pair ((index o).pair (values o (m+1) (Nat.succ_pos _)))

end Reader

@[simp] theorem mask_fee [Fintype I] [DecidableEq I] :
    (Route.mask I).fee 0 = Fintype.card I*3 := rfl

@[simp] theorem parent_fee (o : Fin m) :
    (Route.values o n).fee 0 = n*(depth m*6) := by
  simp [Route.values,Route.vector,Route.index,Route.position]

@[simp] theorem pair_fee (o : Fin m) : (Route.pairAt o).fee 0 = depth m*8 := by
  simp [Route.pairAt,Route.pair,Route.index,Route.position]
  omega

@[simp] theorem graft_fee (o : Fin m) :
    (Route.graft o).fee 0 = m*(depth m*6)+m*3 := by
  simp [Route.graft,Route.pair]

@[simp] theorem trail_fee (o : Fin m) :
    (Route.trail o).fee 0 = depth m*8+(m+1)*(depth m*6) := by
  simp [Route.trail,Route.pair,Route.index,Route.count,Route.position]
  omega

end Rank2.OnlineExposure
