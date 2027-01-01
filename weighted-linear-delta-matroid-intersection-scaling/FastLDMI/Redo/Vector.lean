import FastLDMI.Redo.Complete

/-! # Charging leaf decoding, numbering and execution -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s} {d : Axis V} {A : Store V K} {L : Matrix V V K}
  {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def blocks (d : Axis V) (g : Kernels) (hn : 0 < d.len) (mode : Adapt.Mode)
    (H : ℕ) (s : Fin k → Event V K) (x : Stripe V K) (p : V → V)
    (X Y : Matrix V V K) (D : Finset V) := do
  let e ← OrderTape.index d s
  let b ← Ground.Code.prepare d p Y D x
  restore d e g hn mode H s b p X D

def tape (d : Axis V) (g : Kernels) (hn : 0 < d.len) (mode : Adapt.Mode) (H : ℕ)
    (p : V → V) (X Y : Matrix V V K) (D : Finset V)
    (t : Stripe V K × List (Event V K)) := do
  let x ← Pulse.fst t
  let r ← Pulse.snd t
  let s ← vector r
  blocks d g hn mode H s x p X Y D

namespace Scale
theorem reduce (r : Scale g ε S U B C n n N H M u a) (t : k ≤ n) :
    Scale g ε S U B C n k N H M u a := {r with rows := t}

variable (r : Scale g ε S U B C d.len d.len N H M u a)
  (j : Switch P Q D) (b : A.Cap H ∨ d.len ≤ H)
include r j b

theorem blocks_spec (w : Path P D s) (x : w.x k = stripe A) (t : k ≤ d.len)
    (mode : Adapt.Mode) :
    (blocks d g r.pos mode H s (w.x 0) P.mate P.mat Q.mat D).Ensures
      (Result P Q D A (w.L k))
      (718*(d.len+1)^2 + cost B C ε N d.len d.len H D.card M u a mode) := by
  have ut := OrderTape.index_time d s t
  have l := OrderTape.index_convex w d
  have h := bounded w x (b.imp_right t.trans) (OrderTape.index d s).val
  have y := Ground.Code.prepare_time d P.mate Q.mat D (w.x 0)
  have z : (Ground.Code.prepare d P.mate Q.mat D (w.x 0)).val = base w Q :=
    Ground.Code.prepare_val d (leaves w j)
  have p := ((r.reduce t).restore_spec x j l h d mode).mono (cost_mono t le_rfl mode)
  unfold blocks
  apply Ensures.mono (n:=96*(d.len+1)^2+1+(620*(d.len+1)^2+1+
    cost B C ε N d.len d.len H D.card M u a mode))
  · apply after_time ut
    apply Pulse.fixed z y
    exact p
  linarith [show 0 < (d.len+1)^2 by positivity]

theorem tape_spec (t : Stripe V K × List (Event V K)) (e : ∃ Z, Extracted P D t.1 Z t.2 (stripe A) L)
    (l : t.2.length ≤ d.len) (mode : Adapt.Mode) :
    (tape d g r.pos mode H P.mate P.mat Q.mat D t).Ensures
      (Result P Q D A L)
      (730*(d.len+1)^2 + cost B C ε N d.len d.len H D.card M u a mode) := by
  obtain ⟨Z,c⟩ := e
  obtain ⟨w,x,_,f,z⟩ := c.path
  have p := r.blocks_spec j b w f l mode
  rw [x,z] at p
  unfold tape
  apply Ensures.mono (n:=2+1+(2+1+(4+t.2.length*7+1+
    (718*(d.len+1)^2 + cost B C ε N d.len d.len H D.card M u a mode))))
  · apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed (vector_val t.2) (vector_time t.2).le
    exact p
  nlinarith

end Scale
end
end FastLDMI.Redo
