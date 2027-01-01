import FastLDMI.Former.Assemble

/-! # Deterministic fast solution for a tape of arbitrary height -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [Field K] {k n : ℕ}

def shift (A : Sq K k) :=
  fill (slots k) (slots k) fun i j => do
    let b ← equal (slots k) i j
    let c ← test b (fun _ => ref (1:K)) (fun _ => ref 0)
    let x ← cell A i j
    fsub c x

theorem shift_val (A : Sq K k) : (shift A).val = 1-A := by
  ext i j
  simp only [shift,fill_val,of_apply,bind_val,equal,test_val,ref_val,decide_eq_true_eq,
    cell_val,fsub,sub_apply,Matrix.one_apply]

theorem shift_time (A : Sq K k) : (shift A).time ≤ 6+k*(8+k*23) := by
  refine (fill_time (slots k) (slots k) (n:=19) ?_).trans (by rw [slots_len])
  intro i j
  simp only [bind_time,equal,test_time,ref_time,ite_self,cell_time,fsub]
  decide

def unpack (d : Axis V) (e : V ≃ Fin n) (Y : Mat K k n) :=
  fill (slots k) d fun i j => do
    let a ← read e j
    let y ← read Y i
    read y a

omit [Field K] in
theorem unpack_time (d : Axis V) (e : V ≃ Fin n) (Y : Mat K k n) :
    (unpack d e Y).time ≤ 6+k*(8+d.len*15) := by
  refine (fill_time (slots k) d (n:=11) ?_).trans (by rw [slots_len])
  intro i j
  exact le_rfl

theorem unpack_val (d : Axis V) (e : V ≃ Fin n) (G : Sq K k) (X : Matrix (Fin k) V K) :
    (unpack d e (G * X.submatrix id e.symm)).val = G * X := by
  ext i j
  change (G * X.submatrix id e.symm) i (e j) = _
  simp only [Matrix.mul_apply,submatrix_apply,id_eq,Equiv.symm_apply_apply]

variable [DecidableEq K] {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def dense (d : Axis V) (e : V ≃ Fin n) (g : Kernels) (T : Sq K k)
    (X : Matrix (Fin k) V K) := do
  let w ← ref g.wide
  let b ← ref g.menu
  let p ← ref e.symm
  let A ← shift T
  let L ← packRows p X
  let G ← invoke (generalized w A)
  let Z ← invoke (TimeSplit.run b G L)
  unpack d e Z

def denseFee (B C ε : ℝ) (N n k u : ℕ) :=
  80*(n+1)^2 + Odd.elimRate B ε N u * (k+1)^2 + TimeSplit.fee C ε N * N * ((n+k+1)*u)

theorem dense_spec [Fintype V] [DecidableEq V] {P : Arbor.Input V K} {D : Finset V}
    {s : Fin k → Event V K} (r : Scale g ε S U B C n k N H M u a)
    (d : Axis V) (e : V ≃ Fin n) (w : Path P D s) :
    let y := dense d e g (earlier s) (rho s * w.L 0)
    y.val = delta w ∧ y.time ≤ denseFee B C ε N n k u := by
  have b := r.bank
  have f : MM.Schur.Good g.wide := b.schur.good
  have m : g.menu.Good := b.menu.good
  have y := r.size
  have l := r.rows
  have h := explicit w (generalized_profile f (system s))
  have c := (generalized_le f (system s)).trans (Odd.eliminate_cost b.schur b.positive.le
    K (by omega : k+1 ≤ N) r.wide)
  have z := TimeSplit.wide b.menu b.positive.le K (by omega : 0 < N) (by omega : k ≤ N)
    (by omega : k ≤ N) (by omega : n ≤ N) r.wide
  have o := shift_time (earlier s)
  have t := packRows_le e.symm (rho s * w.L 0)
  have q := unpack_time d e ((generalized g.wide (system s)).value *
    (rho s * w.L 0).submatrix id e.symm)
  rw [size d e] at q
  have es : (shift (earlier s)).val = system s := shift_val _
  simp only [dense,bind_val,bind_time,ref_val,ref_time,invoke_val,invoke_time,es,packRows_val]
  generalize (generalized g.wide (system s)) = I at h c q ⊢
  rw [TimeSplit.run_eq m]
  dsimp only
  rw [unpack_val]
  exact ⟨h,by unfold denseFee; nlinarith [Nat.mul_le_mul_right n l,Nat.mul_le_mul l l]⟩

end
end FastLDMI.Former
