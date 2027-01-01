import FastLDMI.Spoke.Confirm

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Tick Scan.Machine
variable [DecidableEq K]

def solveHit (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K (3000*(d.len+1)) (fun x : (State V K × V) × Option V =>
      x.1.1.resolve x.1.2 x.2) := by
  open Code in
    refine cap (Code.resolve ((left d K (State V K) V).first (Option V))
      ((right d K (State V K) V).first (Option V))
      (right d K (State V K × V) (Option V))) ?_
  norm_num [Atom.time]; omega

def base (d : Axis V) (D : Data V K) (s : State V K) :=
  run (Code.stage d K) (D,s)

def extra (d : Axis V) (s : State V K) (i : V) (a : Option V) :=
  run (solveHit d K) ((s,i),a)

def cycle (d : Axis V) (D : Data V K) (r : List V) :
    List V → State V K → Bool → Tick (State V K)
  | [],s,_ => do
    let _ ← plain true
    base d D s
  | i::l,s,b => do
    let _ ← pair i l
    let w ← run (waiting d K) ((D,s),i)
    flag w (fun _ => do
      let z ← look d D s i r
      peek z (fun _ => do
        let x ← confirm d r D s i b
        cycle d D r l x.1 x.2) (fun a => extra d s i a))
      (fun _ => cycle d D r l s b)

def improves (D : Data V K) (H : Finset V) (s t : State V K) :=
    quota D H t < quota D H s ∨ t.Finished D

def bank (r : List V) (s : State V K) := 4500*(r.length+1)*s.todo.card

def room (d : Axis V) (r l : List V) (b : Bool) :=
    600*l.length + 11000*(d.len+1)+2200*(r.length+1)+credit d b

structure Good (M : Model D) (H : Finset V) (r : List V) (s : State V K) (cost : ℕ)
    (z : Tick (State V K)) : Prop where
  valid : z.val.Valid M
  better : improves D H s z.val
  time : z.time + bank r z.val ≤ cost + bank r s

theorem bank_down (e : s.Next D (some t)) (x : s.Valid M) :
    bank r t ≤ bank r s := by
  apply Nat.mul_le_mul_left
  cases e with
  | wake => exact le_rfl
  | commit i m => have := cost_commit m; omega
  | resolve i a =>
    unfold State.resolve State.up
    dsimp only
    split_ifs <;> exact le_rfl

theorem base_ok (w : s.Valid M) (p : Clear D H s) (d : Axis V) (b : Bool) :
    Good M H r s (room d r [] b) (cycle d D r [] s b) := by
  have a : (base d D s).time ≤ 1 + 10000*(d.len+1) := run_le _ _
  change Good _ _ _ _ _ (plain true >>= fun _ => base d D s)
  have y : (plain true).time = 2 := rfl
  have z : (base d D s).val = s.advance D d := rfl
  rcases s.advances D d with e|⟨q,e⟩
  · refine ⟨(w.advance e).1,Or.inl (smaller w p e),?_⟩
    rw [bind_time,bind_val,z,y]
    have := bank_down (r := r) e w
    unfold room;omega
  refine ⟨?_,Or.inr (by rw [bind_val,z,e];exact q),?_⟩
  · rw [bind_val,z,e];exact w
  rw [bind_time,bind_val,z,e,y]
  unfold room;omega


end
end FastLDMI.Spoke
