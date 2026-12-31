import Rank2.OnlineInner.Survey

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

def bitmapEC (m : ℕ) : EC (bitmap m) permit 16 := by
  emit_ec [@EC.allTests]

def rootsEC (o : Fin m) : EC (roots o) permit 16 := by
  emit_ec [@EC.scan,@threeEC]

@[macro_inline] def centerECRaw (m : ℕ) : EC (Spin.center m) permit 32 := by
  emit_ec [@EC.scan]

@[noinline,nospecialize] def centerECEval (m : ℕ)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Census m) K) :=
  (centerECRaw m).run h x

@[noinline,nospecialize] def centerEC (m : ℕ) : EC (Spin.center m) permit 32 where
  run h x := centerECEval m h x
  ok := fun h _ _ hx => (centerECRaw m).ok h hx
  same := fun h z x => (centerECRaw m).same h z x

def mapsEC (m : ℕ) : EC (prepareMap m) permit 64 := by
  emit_ec [bitmapEC]

def listsEC (m : ℕ) : EC (listClasses m) permit 64 := by
  emit_ec [@EC.allTests]

def classifyEC (o : Fin m) : EC (classifyAt o) sweepCap 512 := by
  have p : EC (prepareMap m) sweepCap 64 := (mapsEC m).mono (by decide) le_rfl
  have q : EC (roots o) sweepCap 16 := (rootsEC o).mono (by decide) le_rfl
  have r : EC (Spin.center m) sweepCap 32 := (centerEC m).mono (by decide) le_rfl
  have s : EC (listClasses m) sweepCap 64 := (listsEC m).mono (by decide) le_rfl
  have t : EC (roster m) sweepCap 128 := (Packets.rosterEC m).mono (by decide) le_rfl
  emit_ec [p,q,r,s,t,@Packets.extractEC]

def searchEC (hd : 6 ≤ d) (m : ℕ) : EC (Spin.search hd m) permit 32 := by
  emit_ec [@EC.scan,@detectEC,@offerEC]

@[macro_inline] def refreshEC {z : Code A (Point d)} {M : Code A (Face m)}
    (e : EC z permit a) (f : EC M permit b) (h : a+b+64 ≤ permit) :
    EC (refresh z M) permit (a+128) := by
  emit_ec [e,f,normalize,openEC]

end Rotation

end Rank2.OnlineInner
