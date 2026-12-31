import Rank2.OnlineInner.Packet

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Internal.Frag
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

@[macro_inline] def entryEC {p : Fin 6 → SiteAddr A m} {i j : SiteAddr A m} {u : ℕ}
    (f : ∀ k, EC (p k) permit a) (r : EC i permit b) (s : EC j permit u)
    (l : Fin 8) : EC (eightP p i j l) permit (a+b+u) := by
  refine Fin.cases ((f 0).up (by omega)) (fun x => ?_) l
  refine Fin.cases ((f 1).up (by omega)) (fun y => ?_) x
  refine Fin.cases ((f 2).up (by omega)) (fun t => ?_) y
  refine Fin.cases ((f 3).up (by omega)) (fun k => ?_) t
  refine Fin.cases ((f 4).up (by omega)) (fun w => ?_) k
  refine Fin.cases ((f 5).up (by omega)) (fun v => ?_) w
  refine Fin.cases (r.up (by omega)) (fun z => ?_) v
  exact Fin.cases (s.up (by omega)) (fun z => Fin.elim0 z) z

@[macro_inline] def chartEC {p : Code A (Probe d m)} (f : EC p permit a)
    (i j : Fin m) (h : 2*a+128 ≤ permit) :
    EC (Spin.chart p i j) permit 128 := by
  emit_ec [@loadEC,@dataEC,@entryEC,f]

def chartBase (d : ℕ) (i j : Fin m) :
    EC (Spin.chart (sights d m) i j) permit 128 :=
  chartEC ((EC.fst.seq EC.fst).seq EC.fst) i j (by decide)

def deltasEC (b : Bool) : EC (deltas b) permit 8 := by emit_ec

def raisedEC (i j : Ax 8) :
    EC (Sheet.raised (Sheet.view (.seq .snd .snd)) 5
      (.mul .fst (.seq (.seq .snd .fst) .fst)) i j : Code Device Scalar) permit 0 := by
  emit_ec [@EC.totalOrd,@invEC]

def raisedTwoEC (i j : Ax 8) :
    EC (Sheet.raised (Sheet.raised (Sheet.view (.seq .snd .snd)) 5
      (.mul .fst (.seq (.seq .snd .fst) .fst))) 4
      (.mul .fst (.seq (.seq .snd .fst) .snd)) i j : Code Device Scalar) permit 0 := by
  emit_ec [raisedEC,@EC.totalOrd,@invEC]

def evaluatorEC (u : Bool) : EC (evaluator u) permit 32 := by
  cases u <;> unfold evaluator <;> simp only [Bool.false_eq_true,↓reduceIte]
  · emit_ec [raisedEC]
  · emit_ec [raisedTwoEC]

def changeEC (d : ℕ) (o : Fin m) (e : Fin samples) (B : Bool) :
    EC (changeF d o e B) permit 64 := by
  emit_ec [@chartBase,evaluatorEC,deltasEC,@scatterEC,@twoEC]

end Rotation

end Rank2.OnlineInner
