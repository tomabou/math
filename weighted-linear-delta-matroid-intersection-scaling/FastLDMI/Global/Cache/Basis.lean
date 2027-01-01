import FastLDMI.Redo.Main

/-! # Recovering the full basis by a triangular Schur solve -/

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

open Former

def recombine (v : Axis V) (s : Fin k → Event V K) (L : Matrix V V K)
    (Y : Matrix (Fin k) V K) := do
  let m ← tab v (read L)
  let f ← tab (slots k) (read Y)
  let z ← Pulse.join m f
  let y ← steps z (record v s Y) k le_rfl
  let t ← Pulse.fst y
  ref (Matrix.of t)

theorem recombine_time (v : Axis V) (s : Fin k → Event V K) (L : Matrix V V K)
    (Y : Matrix (Fin k) V K) (h : k ≤ v.len) :
    (recombine v s L Y).time ≤ 40*(v.len+1)^2 :=
  recover_time v s L Y h

theorem recombine_val (w : Unroll.Path P D s) (v : Axis V) :
    (recombine v s (w.L 0) (delta w)).val = w.L k := by
  have t := steps_induction ((w.L 0 : V → V → K),(delta w : Board V K k))
    (record v s (delta w)) (Former.Correct w) ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    (record_val w v) le_rfl
  ext i j
  exact congrFun (congrFun t.1 i) j

def product (v : Axis V) (e : V ≃ Fin n) (g : Kernels) (s : Fin k → Event V K)
    (p : V → V) (L : Matrix V V K) :=
  Former.sequence (assemble v s p L) (dense v e g) (recombine v s L)

theorem product_spec (r : Scale g ε S U B C n k N H M u a) (j : Switch P Q D)
    (v : Axis V) (e : V ≃ Fin n) (w : Unroll.Path P D s) :
    let y := product v e g s P.mate (w.L 0)
    y.val = w.L k ∧ y.time ≤ 332*(n+1)^2 + denseFee B C ε N n k u := by
  have b : k ≤ v.len := (Redo.size v e).symm ▸ r.rows
  have q := assemble_time v s P.mate (w.L 0) b
  have y := recombine_time v s (w.L 0) (delta w) b
  obtain ⟨z,t⟩ := dense_spec r v e w
  rw [Redo.size v e] at q y
  have a₀ := through (f:=dense v e g) (r:=recombine v s (w.L 0))
    (assemble_val v w j) q z t (recombine_val w v) y
  exact ⟨a₀.1,a₀.2.trans (by linarith only [show 0 < (n+1)^2 by positivity])⟩

end
end FastLDMI.Global.Cache
