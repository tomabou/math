import FastLDMI.Redo.Vector

/-!
# Full ordinary physical rebuild

The mask, input matrix, pivot matrix and mate table are the data passed
to the procedure. The basis matrices of the old and new forest only
appear in the theorem.
-/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {P Q : Arbor.Input V K} {D : Finset V} {d : Axis V} {A : Store V K} {L : Matrix V V K}
  {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def run (d : Axis V) (g : Kernels) (hn : 0 < d.len) (mode : Adapt.Mode)
    (H : ℕ) (p : V → V) (X Y : Matrix V V K) (D : Finset V) (A : Store V K) := do
  let t ← unroll d A
  tape d g hn mode H p X Y D t

def price (B C ε : ℝ) (N n H r M u a : ℕ) (mode : Adapt.Mode) :=
  903*(n+1)^2 + cost B C ε N n n H r M u a mode

namespace Scale
variable (r : Scale g ε S U B C d.len d.len N H M u a)
  (j : PivotAt P Q A.q D) (b : A.Cap H ∨ d.len ≤ H) (v : Forest P All A L)
include r j b v

theorem full (mode : Adapt.Mode) :
    (run d g r.pos mode H P.mate P.mat Q.mat D A).Ensures
      (Result P Q D A L) (price B C ε N d.len H D.card M u a mode) := by
  obtain ⟨x,l,t⟩ := Unroll.verified d j v
  have p := r.tape_spec j.toSwitch b (unroll d A).val x (l.trans_eq d.length_eq.symm) mode
  unfold run price
  apply after_le t (m:=730*(d.len+1)^2 + cost B C ε N d.len d.len H D.card M u a mode)
  · linarith [show 0 < (d.len+1)^2 by positivity]
  exact p

theorem forest (mode : Adapt.Mode) :
    (run d g r.pos mode H P.mate P.mat Q.mat D A).Ensures
      (fun y => ∃ M, Forest Q All y M) (price B C ε N d.len H D.card M u a mode) := by
  apply (r.full j b v mode).post
  rintro y ⟨G,c⟩
  exact ⟨G,j.forest v.toSurface c⟩

end Scale
end
end FastLDMI.Redo
