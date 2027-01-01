import FastLDMI.Audit.Queue.Match
import FastLDMI.Audit.Queue.Levels
import FastLDMI.TS2.Output.Run

/-!
# Instantiation at the actual TS2 dispatcher

The stronger inequality on depth below rules out *every* invocation of
the zero-fuel shortcut in the source queue walker. The implementation
only tests the first two list tags. It still charges the entire computation
of the original control parameters, even though the queue guards do not
need to inspect them.
-/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

open Scaling

variable {N a E D : ℕ}

theorem strict_depth (p : 0 < a) (h : a ≤ 12*N) :
    Volume.count a ≤ 2^(Rates.depth N-1) := by
  have t : Volume.count a ≤ 64*(12*N)*(26*N) := by
    unfold Volume.count
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (by have := bits_le p;omega)
  have u := bits_cover N
  calc
    _ ≤ _ := t
    _ ≤ 2^15*N*N := by linarith [Nat.zero_le (N*N)]
    _ ≤ 2^15*2^bits N*2^bits N := by gcongr
    _ = 2^(15+bits N+bits N) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      unfold Rates.depth Global.largeLimit
      have := bits_pos N
      omega)

variable {K : Type} [Field K] [DecidableEq K] {mode : Bool}
    {o : Local.Desk K} {F : Physical.State a K → Prop} {Q : Moves.Queue a K}

def operate (o : Local.Desk K) (mode : Bool) (N : ℕ) (Q : Moves.Queue a K) := do
  let x ← Output.init a K
  let _ ← Rates.Scalar.levels N
  solve o.bank (Moves.op o mode) Q x

theorem operate_exact (p : 0 < N) (b : 0 < a) (h : a ≤ 12*N)
    (k : Rates.Budget o mode N a E D) (u : Output.Target o mode E F Q) :
    operate o mode N Q = Output.operate o mode N Q := by
  have w : Q.length ≤ 2^(Rates.depth N-1) := by
    have t := u.mass.trans (strict_depth b h)
    have j := Clock.size Q
    omega
  have d : Rates.depth N - 1 + 1 = Rates.depth N := by
    unfold Rates.depth Global.largeLimit
    have := bits_pos N
    omega
  have q := solve_exact k.clock.good (Moves.op o mode) w (Output.init a K).val
  rw [d] at q
  unfold operate Output.operate
  refine plug rfl ?_
  refine plug rfl ?_
  rw [(Rates.Scalar.levels_spec p).1]
  exact q

theorem operate_ok (p : 0 < N) (b : 0 < a) (h : a ≤ 12*N)
    (k : Rates.Budget o mode N a E D) (u : Output.Target o mode E F Q) :
    Counter N (N+N) 1 (Rates.Scalar.count N (N+N) 1) ∧
    operate o mode N Q = Output.operate o mode N Q ∧
    (operate o mode N Q).Ensures F (Volume.run N a E D) := by
  have e := operate_exact p b h k u
  exact ⟨from_input p,e,by rw [e]; exact Output.operate_ok p b h k u⟩

end
end FastLDMI.Audit.Queue
