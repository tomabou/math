import Rank2.Device.Serialize.Packet
import Rank2.Forest.ExposureSlot

/-! Finite tags for the ten sorts of cells used by a six-vertex test. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Rank2.Device.Serialize
open Expose

namespace SlotData

def i := Packet.fin 6
def p := Packet.fin 2
def ip := i.pair p
def ij := i.pair i
def mark := ij.pair ((p.pair p).pair (p.pair p))
def quad := ij.pair ij
def port := p.sum Packet.unit
def fault := quad.pair (port.pair port)
def edge := quad.pair p

def put : Slot 6 → List ℕ → List ℕ
  | .unit,t => 0::t
  | .left a b,t => 1::ip.put (a,b) t
  | .right a b,t => 2::ip.put (a,b) t
  | .edge a b,t => 3::ij.put (a,b) t
  | .mark a b u v,t => 4::mark.put ((a,b),u,v) t
  | .pivot a b,t => 5::ij.put (a,b) t
  | .fault a b c d u v,t => 6::fault.put (((a,b),c,d),u,v) t
  | .enter a b c d u,t => 7::edge.put (((a,b),c,d),u) t
  | .leave a b c d u,t => 8::edge.put (((a,b),c,d),u) t
  | .minor a b c d,t => 9::quad.put ((a,b),c,d) t

def get : List ℕ → Option (Slot 6 × List ℕ)
  | 0::t => some (.unit,t)
  | 1::t => (ip.get t).map fun ((a,b),x) => (.left a b,x)
  | 2::t => (ip.get t).map fun ((a,b),x) => (.right a b,x)
  | 3::t => (ij.get t).map fun ((a,b),x) => (.edge a b,x)
  | 4::t => (mark.get t).map fun (((a,b),u,v),x) => (.mark a b u v,x)
  | 5::t => (ij.get t).map fun ((a,b),x) => (.pivot a b,x)
  | 6::t => (fault.get t).map fun ((((a,b),c,d),u,v),x) => (.fault a b c d u v,x)
  | 7::t => (edge.get t).map fun ((((a,b),c,d),u),x) => (.enter a b c d u,x)
  | 8::t => (edge.get t).map fun ((((a,b),c,d),u),x) => (.leave a b c d u,x)
  | 9::t => (quad.get t).map fun (((a,b),c,d),x) => (.minor a b c d,x)
  | _ => none

end SlotData

def slot : Packet (Slot 6) where
  put := SlotData.put
  get := SlotData.get
  valid := by intro x t;cases x <;> simp [SlotData.put,SlotData.get]

end Rank2.Device.Serialize
