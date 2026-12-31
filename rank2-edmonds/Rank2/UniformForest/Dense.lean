import Rank2.UniformForest.Identity
import Rank2.Forest.RebuildBoundary

/-! The actual activation service at an interval boundary. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest Online
namespace Activation
open Rebuild
variable {A : Wire} {c d : ℕ}
    {M : Memory m p} {T : Task A d m p} {D : Sheet m}
    {E : Support m} {pins : Pointers E p} {a : Spots m p}
    {G : Kit d m} {r : Bank A (Line m) (Fin n)} {e : Fin n → Fin p}

def prepare (d m p : ℕ) : EC (Rebuild.prepare d m p) 4096 32 := by emit_ec

def inlet (d m p : ℕ) :
    Inlet id (Code.get (Code.seq (Code.fst (B:=Images m)) (rawR d m p))) 4096 64 :=
  fullInlet (by intros; emit_ec)

def boundary (d : ℕ) (hk : 2 ≤ k) (hd : Describes D M) :
    FF' (Rebuild.wake (recipe d m k) M (Rebuild.dense d m p)
      (Rebuild.empty m p) id (Code.get (.seq .fst (rawR d m p))))
      (Stamp.view (M:=M) (pins:=Rebuild.empty m p)
        (e:=Rebuild.map (id : Fin p → Fin p))) 4096 (98*m+3*64+680) :=
  wakeRun (machine d m hk (by decide)) (denseDesk d m p) (inlet d m p) hd (Spots.blank _)

end Activation
end Rank2.UniformForest

