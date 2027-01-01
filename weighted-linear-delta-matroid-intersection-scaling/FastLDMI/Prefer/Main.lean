import FastLDMI.Prefer.Control
import FastLDMI.Former.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit Response
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}
open Pulse Redo
variable {v : Axis V} {ε S U B C : ℝ} {T : Kernels} {M N u H a : ℕ}

def Ready (w : Path P D s) (Q : Input V K) (x : Packet V K k) :=
  ∃ π N, Fold.Schedule w Q x.actions π N ∧
    x.labels = List.ofFn (Fold.labels s x.actions π) ∧
    ∀ i, ¬Crossing.Mark s D i → Veil.act (Fold.labels s x.actions π i) = Veil.act (s i)

variable [DecidableEq K]
def finish (v : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (pos : 0 < n)
    (b : Ground.Code.Base V K) (p : V → V) (R : Matrix (Fin k) V K) := do
  let x ← feed v e p b s R
  let o ← control pos e s x
  record v e s o

theorem finish_spec (v : Axis V) (pos : 0 < n) (j : Switch P Q D) (d : Answers w R)
    (h : (limits e s).Bounded H) (l : Ridge.Short s) (r : k ≤ n) :
    (finish v e s pos (base w Q) P.mate R).Ensures (Ready w Q)
      (500*(n+1)^2 + Tier.Forced.calcFee n k H) := by
  unfold finish
  apply Ensures.mono (n:=300*(n+1)^2+1+
      (16+k*13+Tier.Forced.calcFee n k H+1+128*(n+1)^2))
  · apply Pulse.fixed (feed_val v e j w R) (feed_time _ _ _ _ _ _ r)
    apply (controlled j d h pos).then_do
    intro o z
    refine ⟨?_,record_time _ _ _ _ r⟩
    rw [record_val z]
    exact ⟨_,_,z.schedule,rfl,z.kept l⟩
  nlinarith

def run (v : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (pos : 0 < n)
    (T : Kernels) (b : Ground.Code.Base V K) (p : V → V) (L : Matrix V V K) (D : Finset V) := do
  let Z ← ref b.old
  let F ← Former.run v e T s p Z .short
  let X ← solve v e T L D s F
  finish v e s pos b p X

def fee (B C ε : ℝ) (N n k M H p : ℕ) :=
  960*(n+1)^2 + Former.sparseFee n H + Tier.Forced.calcFee n k H +
    Odd.service B C ε N*N*(k+1+2*M*p)

theorem run_spec (r : Scale T ε S U B C n k N H M u a)
    (j : Switch P Q D) (w : Path P D s) (e : V ≃ Fin n)
    (h : (limits e s).Bounded H) (l : Ridge.Short s) (v : Axis V) :
    (run v e s r.pos T (base w Q) P.mate P.mat D).Ensures (Ready w Q)
      (fee B C ε N n k M H D.card) := by
  obtain ⟨z,t⟩ := Former.spec r w h j v .short
  obtain ⟨d,b⟩ := solve_spec v e w j.old r.bank r.rows r.size r.thin r.wide .short
  unfold run
  apply Ensures.mono (n:=2+(332*(n+1)^2 + Former.rate B C ε N n k H u .short + 1 +
    (110*(n+1)^2 + requests B C ε N k D.card u M .short + 1 +
      (500*(n+1)^2 + Tier.Forced.calcFee n k H))))
  · apply local_read
    apply Pulse.fixed z t
    apply after_time b
    exact finish_spec v r.pos j d h l r.rows
  simp only [fee,Former.rate,requests]
  linarith only [show 0 < (n+1)^2 by positivity]

end
end FastLDMI.Prefer
