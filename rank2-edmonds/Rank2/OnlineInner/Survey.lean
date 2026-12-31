import Rank2.OnlineInner.Packet

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack 
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Packets

def measureEC (d : ℕ) (u t : Fin m) : EC (measure d u t) permit 64 := by
  emit_ec [@fourEC,@dataEC,probeEC]

def surveyUnit (d m : ℕ) : EC (survey d m) permit 128 := by
  emit_ec [@measureEC,@EC.allTests,@EC.scan,@graphEC]

def surveyEC (d m : ℕ) : EC (survey d m) tariff 128 :=
  (surveyUnit d m).mono (by decide) le_rfl

@[macro_inline] def verifyECRaw (S : Cluster) (d m : ℕ) :
    EC (Sack.verify (S.lib d m)) tariff 128 := by
  emit_ec [@EC.scan,threeEC,invokeEC]

@[noinline,nospecialize] def verifyECEval (S : Cluster) (d m : ℕ)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Readout d m) K) :=
  (verifyECRaw S d m).run h x

@[noinline,nospecialize] def verifyEC (S : Cluster) (d m : ℕ) :
    EC (Sack.verify (S.lib d m)) tariff 128 where
  run h x := verifyECEval S d m h x
  ok := fun h _ _ hx => (verifyECRaw S d m).ok h hx
  same := fun h z x => (verifyECRaw S d m).same h z x

def singleEC (S : Cluster) (d m : ℕ) : EC (single (S.lib d m)) tariff 512 := by
  emit_ec [surveyEC,verifyEC]

@[macro_inline] def passEC {q : Move m} (b : Bool) (e : EC q tariff a) (h : a+64 ≤ tariff) :
    EC (pass b q) tariff (a+32) := by
  emit_ec [e,@EC.scan,@EC.allTests]

def locateEC (o : Fin m) : EC (locate o) tariff 128 := by
  emit_ec [@passEC]

def rosterEC (m : ℕ) : EC (roster m) permit 128 := by emit_ec [packEC]

@[macro_inline] def scanLegRaw (i : Fin 3) (p : Guard (Fin m → Bag.Task m)) (e : ∀ j, EC (p.spec j) sweepCap 1024) :
    EC (Bag.branch i p.spec) sweepCap 64 := by
  emit_ec [@EC.scan,e]

@[noinline,nospecialize] def scanLegEval (i : Fin 3) (p : Guard (Fin m → Bag.Task m)) (e : ∀ j, EC (p.spec j) sweepCap 1024)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Bag.Input m) K) :=
  (scanLegRaw i p e).run h x

@[noinline,nospecialize] def scanLeg (i : Fin 3) (p : Guard (Fin m → Bag.Task m)) (e : ∀ j, EC (p.spec j) sweepCap 1024) :
    EC (Bag.branch i p.spec) sweepCap 64 where
  run h x := scanLegEval i p e h x
  ok := fun h _ _ hx => (scanLegRaw i p e).ok h hx
  same := fun h z x => (scanLegRaw i p e).same h z x

@[macro_inline] def branchEC (i : Fin 3) {p : Fin m → Bag.Task m}
    (e : ∀ j, EC (p j) sweepCap a) (ha : a ≤ 1024) :
    EC (Bag.branch i p) sweepCap 64 :=
  (scanLeg i (Guard.wrap p) (fun j => ((e j).up ha).adjust
    (by rw [Guard.spec_wrap]))).adjust (by rw [Guard.spec_wrap])

def extractEC (o : Fin m) : EC (Bag.extract o) sweepCap 64 := by
  emit_ec [@branchEC,@Bags.packEC]

def classifyEC (d : ℕ) (o : Fin m) : EC (classify d o) tariff 512 := by
  have g : EC (Docket.graph d m) tariff 4 := (graphEC d m).mono (show permit ≤ tariff by decide) le_rfl
  have e : EC (Bag.extract o) tariff 64 := (extractEC o).mono (show sweepCap ≤ tariff by decide) le_rfl
  have r : EC (roster m) tariff 128 := (rosterEC m).mono (show permit ≤ tariff by decide) le_rfl
  emit_ec [g,e,r]

def ordinaryEC (d : ℕ) (hm : 5 ≤ m) : EC (Sack.ordinary d hm) tariff 32 := by
  have e : EC (Docket.isPrime d hm) tariff 16 := (primeCheck d hm).mono (show sweepCap ≤ tariff by decide) le_rfl
  emit_ec [e,@EC.allTests]

end Packets

end Rank2.OnlineInner
