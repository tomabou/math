import FastLDMI.Spoke.Turn

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Tick
variable [DecidableEq K] {b : Bool}

theorem skip (d : Axis V) (z : ¬s.waits D i) :
    (cycle d D r (i::l) s b).val = (cycle d D r l s b).val ∧
    (cycle d D r (i::l) s b).time ≤ 600 + (cycle d D r l s b).time := by
  rw [cycle]
  have k := run_le (waiting d K) ((D,s),i)
  simp only [bind_val,bind_time,pair,pulse,Pulse.join,flag_val,flag_time,run_val,
    decide_eq_true_eq,if_neg z,true_and];omega

theorem hit (d : Axis V) (z : s.waits D i) (e : collision D s i r = some a) :
    (cycle d D r (i::l) s b).val = s.resolve i a ∧
    (cycle d D r (i::l) s b).time ≤ 600 + 2200*(r.length+1)+3100*(d.len+1) := by
  rw [cycle]
  have k := run_le (waiting d K) ((D,s),i)
  have g : (extra d s i a).time ≤ 1+3000*(d.len+1) := run_le _ _
  obtain ⟨m,h⟩ := look_ok (D := D) (i := i) (s := s) (r := r) d
  simp only [bind_val,bind_time,pair,pulse,Pulse.join,flag_val,flag_time,run_val,
    decide_eq_true_eq,if_pos z,m,e,peek]
  exact ⟨rfl,by omega⟩

theorem pass (d : Axis V) (z : s.waits D i) (e : collision D s i r = none)
    (y : (confirm d r D s i b).val = (t,paidNow D s i b)) :
    (cycle d D r (i::l) s b).val = (cycle d D r l t (paidNow D s i b)).val ∧
    (cycle d D r (i::l) s b).time + credit d (paidNow D s i b) ≤
      600 + 4500*(r.length+1)+credit d b+(cycle d D r l t (paidNow D s i b)).time := by
  rw [cycle]
  have k := run_le (waiting d K) ((D,s),i)
  have g := confirm_time (s := s) (i := i) (D := D) (b := b) (r := r) d
  obtain ⟨m,h⟩ := look_ok (D := D) (i := i) (s := s) (r := r) d
  simp only [bind_val,bind_time,pair,pulse,Pulse.join,flag_val,flag_time,run_val,
    decide_eq_true_eq,if_pos z,m,e,peek,y,true_and]
  omega


end
end FastLDMI.Spoke
