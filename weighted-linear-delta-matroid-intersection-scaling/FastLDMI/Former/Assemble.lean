import FastLDMI.Former.Triangle

/-! # Forming the strictly triangular coefficient array and the right hand side -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] {k : ℕ}
  {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}

def offset (d : Axis V) (s : Fin k → Event V K) :=
  fill (slots k) d fun i j => do
    let x ← read s i
    let a ← ref x.row
    let y ← read a j
    let b ← ref x.hub
    let c ← equal d j b
    test c (fun _ => fsub y 1) (fun _ => ref y)

theorem offset_val (d : Axis V) (s : Fin k → Event V K) :
    (offset d s).val = rho s := by
  ext i j
  simp only [offset,fill_val,of_apply,bind_val,Pulse.read,ref_val,equal,test_val,
    fsub,decide_eq_true_eq,rho,Pi.sub_apply]
  by_cases h : j = (s i).hub
  · subst j; simp [Star.unitVec]
  simp [Star.unitVec,h]

theorem offset_time (d : Axis V) (s : Fin k → Event V K) :
    (offset d s).time ≤ 6+k*(8+d.len*25) := by
  refine (fill_time (slots k) d (n:=21) ?_).trans (by rw [slots_len])
  intro i j
  simp only [bind_time,ref_time,Pulse.read,equal,test_time,fsub]
  split <;> decide

def prior (s : Fin k → Event V K) (R : Matrix (Fin k) V K) :=
  fill (slots k) (slots k) fun i j => do
    let b ← lt j.val i.val
    test b (fun _ => do
      let x ← read s j
      let a ← ref x.hub
      cell R i a) (fun _ => ref 0)

theorem prior_val (s : Fin k → Event V K) :
    (prior s (rho s)).val = earlier s := by
  ext i j
  simp only [prior,fill_val,of_apply,bind_val,Pulse.read,ref_val,lt,test_val,
    cell_val,decide_eq_true_eq,earlier,Fin.lt_def]

omit [DecidableEq V] in
theorem prior_time (s : Fin k → Event V K) (R : Matrix (Fin k) V K) :
    (prior s R).time ≤ 6+k*(8+k*23) := by
  refine (fill_time (slots k) (slots k) (n:=19) ?_).trans (by rw [slots_len])
  intro i j
  simp only [bind_time,lt,test_time,Pulse.read,ref_time,cell_time]
  split <;> decide

def assemble (d : Axis V) (s : Fin k → Event V K) (p : V → V) (L : Matrix V V K) := do
  let R ← offset d s
  let A ← prior s R
  let X ← Ground.Code.right d (slots k) p R L
  Pulse.join A X

theorem assemble_val [Fintype V] (d : Axis V) (w : Path P D s) (b : Switch P Q D) :
    (assemble d s P.mate (w.L 0)).val = (earlier s,rho s * w.L 0) := by
  have a : Ground.Leaves P Q D (w.x 0) (w.L 0) := ⟨b,w.valid 0,w.bottom⟩
  simp only [assemble,bind_val,offset_val,prior_val,Ground.Code.right_val d (slots k)
    a.tiny a.valid.block,Pulse.join]

theorem assemble_time (d : Axis V) (s : Fin k → Event V K) (p : V → V)
    (L : Matrix V V K) (h : k ≤ d.len) :
    (assemble d s p L).time ≤ 280*(d.len+1)^2 := by
  have a := offset_time d s
  have b := prior_time s (rho s)
  have c := Ground.Code.right_time d (slots k) p (rho s) L
  simp only [assemble,bind_time,offset_val,Pulse.join,slots_len] at *
  nlinarith [Nat.mul_le_mul_right d.len h, Nat.mul_le_mul h h]

end
end FastLDMI.Former
