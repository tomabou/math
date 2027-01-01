import FastLDMI.Global.Cache.Tape

/-! # Full matrix recovery from the store and the current chart -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Cache
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {T I W V K : Type} [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq I] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Unroll.Path P D s} {e : V ≃ Fin n} {d : Axis V}
  {A : Store V K} {L X : Matrix V V K} {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def run (d : Axis V) (g : Kernels) (p : V → V) (X : Matrix V V K) (D : Finset V)
    (A : Store V K) := do
  let t ← unroll d A
  tape d g p X D t

def runCost (B C ε : ℝ) (N n u : ℕ) :=
  185*(n+1)^2 + blocksCost B C ε N n n u

private theorem run_bound {x y c : ℕ} (h : x ≤ 172*(n+1)^2) (p : y ≤ 12*(n+1)^2+c) :
    x+1+y ≤ 185*(n+1)^2 + c := by
  linarith only [h,p,show 0 < (n+1)^2 by positivity]

theorem run_spec (r : Scale g ε S U B C d.len d.len N H M u a) (j : PivotAt P P A.q D)
    (f : Forest P All A L) :
    (run d g P.mate P.mat D A).Ensures (fun Y => Y = Table.inBasis L (-P.mat))
      (runCost B C ε N d.len u) := by
  obtain ⟨x,l,h⟩ := Unroll.verified d j f
  unfold run
  apply after_le h (m:=12*(d.len+1)^2 + blocksCost B C ε N d.len d.len u)
  · exact run_bound le_rfl le_rfl
  exact tape_spec r j.toSwitch _ x (l.trans_eq d.length_eq.symm)

end
end FastLDMI.Global.Cache
