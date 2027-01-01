import FastLDMI.Redo.Input

/-! # Returning the instructions and contacts to the physical axes -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {n k : ℕ}
  {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s} {e : V ≃ Fin n} {R : Matrix (Fin k) V K}
  {o : Adapt.Output K k n} {T : Sweep.Tables K k n} {A : Store V K}

def act (d : Axis V) (e : V ≃ Fin n) (o : Adapt.Output K k n) (i : Fin k) := do
  let y ← ref o.step
  let a ← read y i
  let h ← ref a.hub
  let M ← ref a.norm
  let m ← ref e.symm
  let b ← read m h
  let f ← tab d fun j => do
    let u ← read e j
    read M u
  ref (Action.mk b f)

omit [Fintype V] [DecidableEq V] [Field K] in
theorem act_time (d : Axis V) (e : V ≃ Fin n) (o : Adapt.Output K k n) (i : Fin k) :
    (act d e o i).time ≤ 22+d.len*11 := by
  have h := tab_le d (p:=fun j => do let u ← read e j; read (o.step i).norm u)
    (n:=7) (fun _ => le_rfl)
  simp only [act,bind_time,ref_time,ref_val,Pulse.read] at *
  omega

def emit (d : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (y : Stripe V K)
    (o : Adapt.Output K k n) (T : Sweep.Tables K k n) := do
  let g ← tab (slots k) (act d e o)
  let B ← ref T.contacts
  let Z ← reindex d e B
  Replay.Code.run d s g y Z

theorem emit_time (d : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (y : Stripe V K)
    (o : Adapt.Output K k n) (T : Sweep.Tables K k n) (c : k ≤ n) :
    (emit d e s y o T).time ≤ 200*(n+1)^2 := by
  have a := tab_le (slots k) (act_time d e o)
  have b := reindex_le d e T.contacts
  have r := Replay.Code.time d s (acts e o) y (T.contacts.submatrix e e) (by rwa [size d e])
  have h : (tab (slots k) (act d e o)).val = acts e o := rfl
  simp only [emit,bind_time,ref_val,ref_time,h,reindex_val,size d e,slots_len] at *
  nlinarith [Nat.mul_le_mul_right n c]

theorem emit_val {W : Zones k n} (d : Axis V) (p : Plan Q w e R o)
    (t : Tables Q w e o W T) (h : w.x k = stripe A) :
    Assembled P Q D A.toBed (emit d e s (began w Q) o T).val (w.L k) (basis w e o k) := by
  have a : (tab (slots k) (act d e o)).val = acts e o := rfl
  simp only [emit,bind_val,a,ref_val,reindex_val]
  exact (p.script t).result p.swap d h

end
end FastLDMI.Redo
