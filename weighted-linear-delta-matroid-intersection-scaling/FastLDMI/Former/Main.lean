import FastLDMI.Former.Dense
import FastLDMI.Former.Recover

/-! # Cached physical rows are generated from branch instructions -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K] {k n : ℕ}
  {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def choose (v : Axis V) (e : V ≃ Fin n) (g : Kernels) (s : Fin k → Event V K)
    (T : Sq K k) (X : Matrix (Fin k) V K) (mode : Adapt.Mode) :=
  test (match mode with | .short => true | .dense => false)
    (fun _ => sparse v s T X) (fun _ => dense v e g T X)

def rate (B C ε : ℝ) (N n k H u : ℕ) : Adapt.Mode → ℕ
  | .short => sparseFee n H
  | .dense => denseFee B C ε N n k u

def sequence {A X Y Z : Type} (p : Pulse (A × X)) (f : A → X → Pulse Y) (r : Y → Pulse Z) := do
  let t ← p
  let a ← Pulse.fst t
  let x ← Pulse.snd t
  let y ← f a x
  r y

theorem through {A X Y Z : Type} {p : Pulse (A × X)} {f : A → X → Pulse Y} {r : Y → Pulse Z}
    {α : A} {x : X} {y : Y} {z : Z} {b c l : ℕ} (h : p.val = (α,x)) (m : p.time ≤ b)
    (e : (f α x).val = y) (t : (f α x).time ≤ c) (v : (r y).val = z) (w : (r y).time ≤ l) :
    (sequence p f r).val = z ∧ (sequence p f r).time ≤ b+c+l+8 := by
  simp only [sequence,bind_val,bind_time,h,Pulse.fst,Pulse.snd,e,v]
  exact ⟨trivial,by omega⟩

def run (v : Axis V) (e : V ≃ Fin n) (g : Kernels) (s : Fin k → Event V K)
    (p : V → V) (L : Matrix V V K) (mode : Adapt.Mode) :=
  sequence (assemble v s p L) (fun T X => choose v e g s T X mode) (recover v s L)

variable [Fintype V] (r : Scale g ε S U B C n k N H M u a) (w : Path P D s)
  (h : (limits e s).Bounded H)
include r w h

theorem choose_spec (v : Axis V) (mode : Adapt.Mode) :
    let y := choose v e g s (earlier s) (rho s * w.L 0) mode
    y.val = delta w ∧ y.time ≤ 2 + rate B C ε N n k H u mode := by
  cases mode <;> simp only [choose,test_val,test_time,if_true,Bool.false_eq_true,if_false,rate]
  · exact ⟨sparse_val w v,Nat.add_le_add_left (sparse_time w v h r.rows _) 2⟩
  · obtain ⟨p,q⟩ := dense_spec r v e w
    exact ⟨p,Nat.add_le_add_left q 2⟩

theorem spec (j : Switch P Q D) (v : Axis V) (mode : Adapt.Mode) :
    let y := run v e g s P.mate (w.L 0) mode
    y.val = forms w ∧ y.time ≤ 332*(n+1)^2 + rate B C ε N n k H u mode := by
  have b : k ≤ v.len := (size v e).symm ▸ r.rows
  have q := assemble_time v s P.mate (w.L 0) b
  have y := recover_time v s (w.L 0) (delta w) b
  obtain ⟨z,t⟩ := choose_spec r w h v mode
  rw [size v e] at q y
  have a := through (f:=fun T X => choose v e g s T X mode) (r:=recover v s (w.L 0))
    (assemble_val v w j) q z t (recover_val w v) y
  exact ⟨a.1,a.2.trans (by linarith only [show 0 < (n+1)^2 by positivity])⟩

end
end FastLDMI.Former
