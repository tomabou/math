import FastLDMI.TS2.Front.Budget
import FastLDMI.TS2.Compress.Expand
import FastLDMI.Pulse.Sum

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

abbrev Read (V K : Type) := V → V → Pulse K

structure Sensor (B : Matrix V V K) (get : Read V K) : Prop where
  val : ∀ i j, (get i j).val = B i j
  time : ∀ i j, (get i j).time ≤ 64

variable {get : Read V K}
def row (d : Axis V) (e : Fin m → V) (get : Read V K) (f : V → K) (x : V) (o : Bool) (i : V) :
    Fin (m+2) → Pulse K :=
  Fin.cases (do
    let b ← Pulse.equal d i x
    let u ← Pulse.either o b
    Pulse.test u (fun _ => ref 1) (fun _ => ref 0)) fun j => do
    let _ ← Pulse.minus j.succ.val 1
    let _ ← ref false
    Fin.cases (motive := fun _ => Pulse K) (do let _ ← ref true; read f i) (fun k => do
      let _ ← Pulse.minus k.succ.val 1
      let _ ← ref false
      let r ← read e k
      get i r) j

def σ (e : Fin m → V) (B : Matrix V V K) (f : V → K) (x : V) (o : Bool) :=
  Matrix.of fun i => Fin.cons (if o = true ∨ i = x then (1:K) else 0) (Fin.cons (f i) fun j => B i (e j))

theorem row_val (d : Axis V) (e : Fin m → V) (r : Sensor B get) (f : V → K) (x : V) (o : Bool) (i : V) (j : Fin (m+2)) :
    (row d e get f x o i j).val = σ e B f x o i j := by
  cases j using Fin.cases with
  | zero => simp only [row,Fin.cases_zero,bind_val,Pulse.test_val,Pulse.equal,Pulse.either_val,
      decide_eq_true_eq,ref_val,σ,of_apply,Fin.cons_zero]
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ k => exact r.val i (e k)

theorem row_time (d : Axis V) (e : Fin m → V) (r : Sensor B get) (f : V → K) (x : V) (o : Bool) (i : V) (j : Fin (m+2)) :
    (row d e get f x o i j).time ≤ 96 := by
  cases j using Fin.cases with
  | zero =>
    simp only [row,Fin.cases_zero,bind_time,Pulse.test_time,ref_time,Pulse.equal,Pulse.either]
    split_ifs <;> omega
  | succ j => cases j using Fin.cases with
    | zero => exact Nat.le_of_ble_eq_true rfl
    | succ k =>
      have z := r.time i (e k)
      simp only [row,Fin.cases_succ,bind_time,bind_val,Pulse.minus,ref_time,Pulse.read]
      omega

def sample (d : Axis V) (e : Fin m → V) (get : Read V K) (f : V → K) (x : V) (o : Bool) :=
  fill d (Strip.fin (m+2)) (row d e get f x o)

theorem sample_val (d : Axis V) (e : Fin m → V) (r : Sensor B get) (f : V → K) (x : V) (o : Bool) :
    (sample d e get f x o).val = σ e B f x o := by
  ext i j
  exact row_val d e r f x o i j

theorem sample_time (d : Axis V) (e : Fin m → V) (r : Sensor B get) (f : V → K) (x : V) (o : Bool) :
    (sample d e get f x o).time ≤ 6+d.len*(8+(m+2)*100) := by
  refine (fill_time _ _ (row_time d e r f x o)).trans ?_
  rw [Strip.fin_len]

end Chip

end
end FastLDMI.TS2
