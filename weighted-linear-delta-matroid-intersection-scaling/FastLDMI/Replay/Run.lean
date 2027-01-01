import FastLDMI.Replay.Write

/-! # The paid forward sweep of the instruction tape -/
open Matrix Finset LDMI
namespace FastLDMI.Replay
open Polar Arbor Unroll Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] {k : ℕ}
  {P Q : Input V K} {D : Finset V} {y : Stripe V K}
  {s : Fin k → Event V K} {g : Fin k → Action V K}
  {A : Matrix V V K} {T : Store V K}

namespace Code

def perform (d : Axis V) (s : Fin k → Event V K) (g : Fin k → Action V K)
    (A : Matrix V V K) (i : Fin k) (y : Stripe V K) := do
  let e ← read s i
  let h ← read g i
  write d e h y A

def run (d : Axis V) (s : Fin k → Event V K) (g : Fin k → Action V K)
    (y : Stripe V K) (A : Matrix V V K) := do
  let z ← steps y (perform d s g A) k le_rfl
  render d z A

theorem time (d : Axis V) (s : Fin k → Event V K) (g : Fin k → Action V K)
    (y : Stripe V K) (A : Matrix V V K) (h : k ≤ d.len) :
    (run d s g y A).time ≤ 160*(d.len+1)^2 := by
  have step (i : Fin k) (y : Stripe V K) : (perform d s g A i y).time ≤ 72+80*d.len := by
    simp only [perform,bind_time,Pulse.read]
    have := write_time d (s i) (g i) y A; omega
  rw [run,bind_time]
  have w := steps_le y step (le_refl k)
  have b := render_le d (steps y (perform d s g A) k le_rfl).val A
  nlinarith [Nat.mul_le_mul_right d.len h]

end Code

variable [Fintype V]

/-- Simultaneous firings may be computed by a different order of
matrix operations. The stage-indexed equations relate their result
to the sequential execution. -/
structure Script (Q : Input V K) (w : Path P D s) (g : Fin k → Action V K)
    (y : Stripe V K) (A : Matrix V V K) where
  N : ℕ → Matrix V V K
  q : ℕ → V → ℤ
  start : Match P Q D (w.x 0) y (w.L 0) (N 0)
  base : q 0 = y.q
  price : ∀ i : Fin k, q (i.val+1) = pay (s i) (g i) (q i)
  change : ∀ i : Fin k, N (i.val+1) = fan (g i).hub (g i).row * N i
  action : ∀ i : Fin k, Correct P D (s i) (g i) (w.L (i.val+1)) (N i) (q i)
  read : ∀ i : Fin k, Seen Q (w.x i) (N i) A (fun j => j ∈ (s i).scope)
  final : Seen Q (w.x k) (N k) A All

namespace Script
variable {w : Path P D s} (a : Script Q w g y A) (h : Switch P Q D)
include h
open Code

theorem replay (d : Axis V) :
    let z := steps y (perform d s g A) k le_rfl
    Match P Q D (w.x k) z.val (w.L k) (a.N k) ∧ z.val.q = a.q k := by
  apply steps_induction y (perform d s g A)
    (fun t z => Match P Q D (w.x t) z (w.L t) (a.N t) ∧ z.q = a.q t)
    ⟨a.start,a.base.symm⟩
  intro i z e
  have v := a.action i
  rw [← e.2] at v
  simp only [perform,bind_val,Pulse.read,write_val,a.change,a.price,← e.2]
  exact ⟨extend h e.1 (w.step i) v (a.read i),rfl⟩

theorem result (d : Axis V) (r : w.x k = stripe T) :
    Assembled P Q D T.toBed (Code.run d s g y A).val (w.L k) (a.N k) := by
  have b := (a.replay h d).1
  have c := a.final
  rw [r] at b c
  rw [Code.run,bind_val,render_val]
  exact assembled b c

end Script

end
end FastLDMI.Replay
