import Rank2.OnlineExposure.Search
import Rank2.OnlineExposure.Signals
import Rank2.OnlineInner.Components

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Audit OnlineInner
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Search

def mask (x : MaskBits m) : EC (Cut.emit A (carrier x)) sweepCap 2 :=
  masksEC x (fun _ => Iff.rfl)

def edges (e : EdgeBits m) : EC (Dispatch.matrix A (relation e)) sweepCap 2 :=
  EC.tab (fun i => mask (e i)) (by apply of_decide_eq_true;rfl)

noncomputable def plant (o : Fin m) (e : EdgeBits m) (v x : MaskBits m) :
    Code A (Track m) :=
  .seq (.pair (Dispatch.matrix A (relation e))
    (.pair (Cut.emit A (carrier v)) (Cut.emit A (carrier x)))) (Grow.parents o)

def plantEC (o : Fin m) (e : EdgeBits m) (v x : MaskBits m) :
    EC (plant (A:=A) o e v x) sweepCap 128 :=
  (((edges e).pair ((mask v).pair (mask x))).seq
    ((parents o).mono (by decide) le_rfl)).up (by decide)

def build (o : Fin m) (e : EdgeBits m) (v x : MaskBits m) :
    Select A B (Grow.Parent m) :=
  fun k => Cmd.hand (Reader.parent o) (plantEC o e v x) k

noncomputable def fork (o : Fin m) (p : Grow.Parent m) (x y : MaskBits m) (b : Bool) :
    Code A (Grow.Pair m) :=
  .seq (.pair (Dispatch.load A p)
    (.pair (Cut.emit A (carrier x)) (Cut.emit A (carrier y)))) (Grow.find o b)

def forkEC (o : Fin m) (p : Grow.Parent m) (x y : MaskBits m) (b : Bool) :
    EC (fork (A:=A) o p x y b) sweepCap 128 :=
  ((((parent p).mono (show permit ≤ sweepCap by decide) le_rfl).pair
    ((mask x).pair (mask y))).seq ((boundary o b).mono (by decide) le_rfl)).up (by decide)

def cut (o : Fin m) (p : Grow.Parent m) (x y : MaskBits m) (b : Bool) :
    Select A B (Fin m × Fin m) :=
  fun k => Cmd.hand (Reader.pairAt o) (forkEC o p x y b) k

noncomputable def extend (p : Grow.Parent m) (x : MaskBits m) (u t : Fin m) :
    Code A (Both (Track m) (Cut.Mask m)) :=
  .pair (.write (Dispatch.load A p) (.addr t) (.addr u))
    (.write (Cut.emit A (carrier x)) (.addr t) (.flag true))

def extendEC (p : Grow.Parent m) (x : MaskBits m) (u t : Fin m) :
    EC (extend (A:=A) p x u t) sweepCap 16 := by
  have l : EC (Dispatch.load A p) sweepCap 4 := (parent p).mono (by decide) le_rfl
  emit_ec [l,@mask]

def graft (p : Grow.Parent m) (x : MaskBits m) (u t : Fin m) :
    Select A B (Grow.Parent m × MaskBits m) :=
  fun k => Cmd.hand (Reader.graft u) (extendEC p x u t) k

abbrev Report (m : ℕ) := Both (AddrV (m+1)) (Both (AddrV m) (Grow.MapW m))
abbrev Result (m : ℕ) := Fin (m+1) × Fin m × Grow.Route m

def pack (m : ℕ) : Code (Grow.Reply m) (Report m) :=
  .pair (.bounded .fst ⟨0,Nat.succ_pos m⟩) .snd

noncomputable def extract (p : Grow.Parent m) (y : MaskBits m) (t r : Fin m) :
    Code A (Report m) :=
  .seq (.pair (Dispatch.load A p) (.pair (Cut.emit A (carrier y)) (.pair (.addr t) (.addr r))))
    (.seq (Grow.follow m) (pack m))

def extractEC (p : Grow.Parent m) (y : MaskBits m) (t r : Fin m) :
    EC (extract (A:=A) p y t r) sweepCap 128 := by
  have l : EC (Dispatch.load A p) sweepCap 4 := (parent p).mono (by decide) le_rfl
  have v : EC (Grow.follow m) sweepCap 64 := (trail m m le_rfl).mono (by decide) le_rfl
  emit_ec [l,v,@mask]

def path (p : Grow.Parent m) (y : MaskBits m) (t r : Fin m) :
    Select A B (Result m) :=
  fun k => Cmd.hand (Reader.trail t) (extractEC p y t r) k

end Search

end Rank2.OnlineExposure
