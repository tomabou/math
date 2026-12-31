import Rank2.OnlineExposure.Graph
import Rank2.OnlineInner.Solve

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program

def matrixEC (d k : ℕ) (σ : Fin 6 → Fin m) : EC (subF d k σ) permit 8 := by
  emit_ec [@readEC]

def panelEC (i j : Fin 6) (r t : Fin 2) :
    EC (Device.panel.normalF i j r t) permit 0 := by emit_ec [@EC.totalOrd]

def arrowEC (i j r t : Fin 6) :
    EC (Gate.direction Device.panel i j r t) permit 0 := by
  emit_ec [panelEC,@EC.allTests]

def probeEC : ∀ p : Tag 6, EC (Device.probe p) permit 0
  | .edge _ _ => by rw [Device.probe];emit_ec [panelEC]
  | .large _ _ => by rw [Device.probe];emit_ec [panelEC,@EC.totalOrd]
  | .arc _ _ _ _ => by rw [Device.probe];emit_ec [panelEC,arrowEC]

def queryEC (d k : ℕ) (p : Tag m) : EC (Device.query d k p) permit 16 := by
  emit_ec [@matrixEC,probeEC]

def readFaceEC : EC readFace permit 64 := by emit_ec

def sampleEC (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) :
    EC (Device.sample k σ hd) permit 128 := by
  emit_ec [readFaceEC,@matrixEC]

def alarmEC (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) :
    EC (alarm k σ hd) permit 256 := by
  emit_ec [@sampleEC,testEC]

def witnessEC (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) :
    EC (witnessF k σ hd) permit 32 := by
  emit_ec [@sampleEC,searchSix,@scatterEC]

def leaveEC (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) :
    EC (leave k σ hd) permit 256 := by
  emit_ec [@witnessEC]

def replyEC (d k : ℕ) (x y r : Fin m) :
    EC (Device.reply (incumbent d m k) x y r) permit 16 := by emit_ec

def prepareEC (d m k : ℕ) : EC (Device.prepare d m k) permit 512 := by
  emit_ec [loadEC]

def recordEC (d : ℕ) (l : Fin k) (x : Fin m) :
    EC (recordF d l x) permit 256 := by emit_ec [@appendEC]

end Program

end Rank2.OnlineExposure
