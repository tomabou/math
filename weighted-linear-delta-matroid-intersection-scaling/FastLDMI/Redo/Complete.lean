import FastLDMI.Former.Main
import FastLDMI.Unroll.Height
import FastLDMI.Pulse.Rule

/-! # Postorder execution with inferred physical rows -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s} {e : V ≃ Fin n} {A : Store V K}
  {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def Result (P Q : Arbor.Input V K) (D : Finset V) (A : Store V K) (L : Matrix V V K)
    (T : Store V K) := ∃ Y, Assembled P Q D A.toBed T L Y

def restore (d : Axis V) (e : V ≃ Fin n) (g : Kernels) (hn : 0 < n) (mode : Adapt.Mode)
    (H : ℕ) (s : Fin k → Event V K) (b : Ground.Code.Base V K) (p : V → V)
    (L : Matrix V V K) (D : Finset V) := do
  let Z ← ref b.old
  let F ← Former.run d e g s p Z mode
  dispatch d e g hn mode H s b p L D F

def cost (B C ε : ℝ) (N k n H r M u a : ℕ) (mode : Adapt.Mode) :=
  335*(n+1)^2 + Former.rate B C ε N n k H u mode + fee B C ε N k n H r M u a mode

theorem cost_mono {r r' : ℕ} (h : k ≤ n) (b : r ≤ r') (mode : Adapt.Mode) :
    cost B C ε N k n H r M u a mode ≤ cost B C ε N n n H r' M u a mode := by
  cases mode <;> simp only [cost,fee,replayCost,Former.rate,Former.denseFee,requests,Adapt.cost]
    <;> gcongr

omit [DecidableEq K] in
theorem bounded (w : Path P D s) (x : w.x k = stripe A) (b : A.Cap H ∨ k ≤ H)
    (e : V ≃ Fin n) : (limits e s).Bounded H := by
  intro j
  rcases b with h|h
  · simpa [MM.Schur.mask] using w.depth x h (e.symm j)
  exact (card_le_univ _).trans ((Fintype.card_fin k).le.trans h)

namespace Scale
variable (r : Scale g ε S U B C n k N H M u a)
  (x : w.x k = stripe A) (j : Switch P Q D) (l : (limits e s).Convex)
  (h : (limits e s).Bounded H)
include r x j l h

theorem restore_spec (d : Axis V) (mode : Adapt.Mode) :
    (restore d e g r.pos mode H s (base w Q) P.mate P.mat D).Ensures
      (Result P Q D A (w.L k)) (cost B C ε N k n H D.card M u a mode) := by
  obtain ⟨z,t⟩ := Former.spec r w h j d mode
  have f := r.dispatch_spec x j l h d mode
  unfold restore
  apply Ensures.mono (n:=2+((332*(n+1)^2 + Former.rate B C ε N n k H u mode)+1+
      fee B C ε N k n H D.card M u a mode))
  · apply local_read
    apply Pulse.fixed z t
    exact f
  unfold cost
  linarith [show 0 < (n+1)^2 by positivity]

end Scale
end
end FastLDMI.Redo
