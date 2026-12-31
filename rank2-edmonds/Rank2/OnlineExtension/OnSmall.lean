import Rank2.OnlineExtension.Fallback

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

open Assembly
variable [Fact p.Prime] [CharP K p] [DecidableEq K]
    {z : Vector K d} {T : Lift} {C : ℕ}
    {f : Solver d m} {full : Bool} {peak : ℕ → ℕ}

def localCost (C r d m w : ℕ) :=
  8192*(d+m^2)*limit d^4 + Pool.budget C r d m w + 32

def localRun (T : Lift) (f : Solver d m)
    (hp : p < d) (hz : ∀ i, z.get i = (i.val:K)) (B : Buf m K) : Run (ℕ × Support m) :=
  let y := Pool.process p d B
  have hy := (Pool.process_ok hp B).val
  let t := y.val.select T f hp hz B hy.1 hy.2
  ⟨t.val,y.work+t.work+32,max y.peak t.peak⟩

theorem local_ok (ht : Tower T C r) (hf : Solves f full w peak)
    (hp : p < d) (hz : ∀ i, z.get i = (i.val:K)) (B : Basic m K) :
    Post (localRun T f hp hz B.buf) (localCost C r d m w) (peak 0) (Keeps full B) := by
  have hy := Pool.process_ok hp B.buf
  have hu := Pool.select_ok (M:=B) ht hf hp hz hy.val.1 hy.val.2
  exact ⟨hu.val,Nat.add_le_add_right (Nat.add_le_add hy.work hu.work) _,
    max_le (hy.peak.trans (Nat.zero_le _)) hu.peak⟩

end Rank2.OnlineExtension.Span
