import FastLDMI.Redo.Call

/-! # One execution, starting from the old physical rows -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s} {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {A : Store V K}
  {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def after (d : Axis V) (e : V ≃ Fin n) (g : Kernels) (hn : 0 < n) (mode : Adapt.Mode)
    (H : ℕ) (s : Fin k → Event V K) (b : Ground.Code.Base V K) (p : V → V)
    (R : Matrix (Fin k) V K) := do
  let x ← feed d e p b s R
  let o ← control g hn mode x
  let t ← call g H x o
  let y ← ref b.stripe
  emit d e s y o t

def dispatch (d : Axis V) (e : V ≃ Fin n) (g : Kernels) (hn : 0 < n) (mode : Adapt.Mode)
    (H : ℕ) (s : Fin k → Event V K) (b : Ground.Code.Base V K) (p : V → V)
    (L : Matrix V V K) (D : Finset V) (F : Matrix (Fin k) V K) := do
  let R ← solve d e g L D s F
  after d e g hn mode H s b p R

def replayCost (C ε : ℝ) (N k n H u a : ℕ) (mode : Adapt.Mode) :=
  530*(n+1)^2+Adapt.cost C ε N k n H u mode+(Sweep.charge C ε n+64)*n^2*a

def fee (B C ε : ℝ) (N k n H r M u a : ℕ) (mode : Adapt.Mode) :=
  111*(n+1)^2 + requests B C ε N k r u M mode + replayCost C ε N k n H u a mode

namespace Scale
variable (r : Scale g ε S U B C n k N H M u a)
  (x : w.x k = stripe A) (j : Switch P Q D) (l : (limits e s).Convex)
  (h : (limits e s).Bounded H)
include r x j l h

theorem after_spec (d : Axis V) (mode : Adapt.Mode) (z : Answers w R) :
    let t := after d e g r.pos mode H s (base w Q) P.mate R
    (∃ L, Assembled P Q D A.toBed t.val (w.L k) L) ∧
      t.time ≤ replayCost C ε N k n H u a mode := by
  obtain ⟨p,c⟩ := r.normalize j z h mode
  obtain ⟨v,b⟩ := r.motion p l h
  have y := emit_val d p v x
  let f := inputs w Q e R
  let o := (control g r.pos mode f).val
  have i := emit_time d e s (began w Q) o (call g H f o).val r.rows
  have q := feed_time d e P.mate (base w Q) s R r.rows
  simp only [after,bind_val,bind_time,ref_val,ref_time,feed_val d e j]
  refine ⟨⟨_,y⟩,?_⟩
  change (feed d e P.mate (base w Q) s R).time + 1 +
    ((control g r.pos mode f).time + 1 +
      ((call g H f o).time + 1 + (1+1+(emit d e s (began w Q) o (call g H f o).val).time))) ≤ _
  unfold replayCost
  dsimp only [o,f] at *
  linarith [show 0 < (n+1)^2 by positivity]

theorem dispatch_spec (d : Axis V) (mode : Adapt.Mode) :
    let t := dispatch d e g r.pos mode H s (base w Q) P.mate P.mat D (forms w)
    (∃ L, Assembled P Q D A.toBed t.val (w.L k) L) ∧
      t.time ≤ fee B C ε N k n H D.card M u a mode := by
  obtain ⟨v,b⟩ := solve_spec d e w j.old r.bank r.rows r.size r.thin r.wide mode
  obtain ⟨p,c⟩ := r.after_spec x j l h d mode v
  refine ⟨p,?_⟩
  rw [dispatch,bind_time,fee]
  linarith [show 0 < (n+1)^2 by positivity]

end Scale
end
end FastLDMI.Redo
