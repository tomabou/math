import Rank2.Device.Serialize.Packet
import Rank2.Forest.ExposureAxis
import Rank2.Forest.ExposureInteger

/-! A polynomial recipe is an ordinary prefix tree with three tags.
The initial depth gives a termination bound for malformed input. -/
set_option autoImplicit false
namespace Rank2.Device.Serialize
open Rank2.Expose Rank2.Expose.Polys

def variableSlot : Packet (Axis.Variables 6) :=
  let q := ((Packet.fin 6).pair (Packet.fin 2)).option
  (Packet.fin 6).sum (q.pair q)

namespace Tree
variable {α : Type}

def depth : Recipe α → ℕ
  | .int _ => 1
  | .add p q => max (depth p) (depth q) + 1
  | .times p _ => depth p + 1

def put (a : Packet α) : Recipe α → List ℕ → List ℕ
  | .int z,t => 0::Packet.int.put z t
  | .add p q,t => 1::put a p (put a q t)
  | .times p i,t => 2::put a p (a.put i t)

def get (a : Packet α) : ℕ → List ℕ → Option (Recipe α × List ℕ)
  | 0,_ => none
  | _+1,0::t => (Packet.int.get t).map fun (z,x) => (.int z,x)
  | n+1,1::t => do
    let (p,t) ← get a n t
    let (q,t) ← get a n t
    return (.add p q,t)
  | n+1,2::t => do
    let (p,t) ← get a n t
    let (i,t) ← a.get t
    return (.times p i,t)
  | _ ,_ => none

theorem valid (a : Packet α) (x : Recipe α) (t : List ℕ) {n : ℕ}
    (h : depth x ≤ n) : get a n (put a x t) = some (x,t) := by
  induction x generalizing n t with
  | int z =>
    cases n with
    | zero => simp [depth] at h
    | succ n => simp [get,put]
  | add p q hp hq =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      have h' : depth p ≤ n ∧ depth q ≤ n := by simpa [depth] using h
      simp [get,put,hp _ h'.1,hq _ h'.2]
  | times p i hp =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      have h' : depth p ≤ n := by simpa [depth] using h
      simp [get,put,hp _ h']

def codec (a : Packet α) : Packet (Recipe α) where
  put x t := depth x :: put a x t
  get
    | [] => none
    | n::t => get a n t
  valid x t := valid a x t le_rfl

end Tree
end Rank2.Device.Serialize
