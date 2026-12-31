import Rank2.Device.Serialize.Packet
import Rank2.UniformMM.Table

/-! Five natural dimensions, then three row-major integer tensors.
An integer is represented by its Int constructor and its argument. -/
set_option autoImplicit false
namespace Rank2.Device.Serialize
open UniformMM

def tensor (r i k : ℕ) : Packet (Tensor r i k) :=
  ((Packet.int.vector k).vector i).vector r

def triplet (i j k r : ℕ) :
    Packet (Tensor r i k × Tensor r k j × Tensor r i j) :=
  (tensor r i k).pair ((tensor r k j).pair (tensor r i j))

def putConfig (x : Config) : List ℕ :=
  x.d :: x.i :: x.j :: x.k :: x.r ::
    (triplet x.i x.j x.k x.r).put (x.rules.a,x.rules.b,x.rules.c) []

def getConfig : List ℕ → Option Config
  | d::i::j::k::r::l =>
    ((triplet i j k r).finish l).map fun (a,b,c) => ⟨d,i,j,k,r,a,b,c⟩
  | _ => none

@[simp] theorem get_putConfig (x : Config) : getConfig (putConfig x) = some x := by
  simp [putConfig,getConfig]

end Rank2.Device.Serialize
