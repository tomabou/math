import FastLDMI.TS2.Oracle.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype I] [DecidableEq I] {s : Slots V} {B : Matrix V V K}
    {h : V → V} {f r : V → K} {D E : Finset V} {u : Axis V} {p : Strip.Rig I (V ⊕ V)}
    {m n k l N : ℕ} {β : MM.Bank}
open Pulse (invoke invoke_val invoke_time)
variable {e : V ≃ Fin n} {x : Bed V K} {X : Info V K}

def price (e : V ≃ Fin n) (x : Bed V K) :=
  fill (Strip.fin n) (Strip.fin n) fun i j => do
    let a ← read e.symm i
    let b ← read e.symm j
    let y ← read x.q a
    let z ← read x.q b
    let p ← Pulse.intAdd y z
    let g ← Pulse.intEq p 0
    test g (fun _ => cell x.B a b) (fun _ => ref 0)

theorem price_val (e : V ≃ Fin n) (x : Bed V K) :
    (price e x).val = (tight x.q x.B).submatrix e.symm e.symm := by
  ext i j
  simp only [price,fill_val,of_apply,bind_val,Pulse.read,Pulse.intAdd,Pulse.intEq,test_val,
    decide_eq_true_eq,cell_val,ref_val,submatrix_apply,tight_apply]

theorem price_time (e : V ≃ Fin n) (x : Bed V K) :
    (price e x).time ≤ 6+n*(8+n*37) := by
  unfold price
  refine (fill_time _ _ (n := 33) ?_).trans ?_
  · intro i j
    simp only [bind_time,Pulse.read,Pulse.intAdd,Pulse.intEq,test_time,cell_time,ref_time]
    split <;> decide
  rw [Strip.fin_len]


end
end FastLDMI.TS2.Transfer
