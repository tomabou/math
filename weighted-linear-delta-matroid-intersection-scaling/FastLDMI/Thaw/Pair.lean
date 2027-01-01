import FastLDMI.Thaw.Undo
import FastLDMI.Thaw.Rare

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}

def sample (i j : V) (z : Term V V K) := do
  let f ← fst z
  let g ← snd z
  let a ← read f j
  let b ← read g i
  fmul a b

def evalCell (A : Matrix V V K) (L : List (Term V V K)) (i j : V) := do
  let z ← cell A i j
  roll L (sample i j) z fadd

def actual (A : Matrix V V K) (L : List (Term V V K)) := A + (effects L)ᵀ

theorem eval_val (A : Matrix V V K) (L : List (Term V V K)) (i j : V) :
    (evalCell A L i j).val = actual A L i j := by
  induction L with
  | nil => simp [evalCell,cell_val,roll,actual]
  | cons u L ih =>
    change u.1 j * u.2 i + (evalCell A L i j).val = _
    rw [ih]
    simp only [actual,effects_cons,add_apply,transpose_apply,add_apply,Shear.piece,of_apply]
    abel

theorem eval_le (A : Matrix V V K) (L : List (Term V V K)) (i j : V) :
    (evalCell A L i j).time ≤ 11 + L.length*26 := by
  rw [evalCell,bind_time,cell_time]
  have t := roll_le L (cell A i j).val fadd (p:=sample i j)
    (n:=17) (m:=3) (fun _ => le_rfl) (fun _ _ => le_rfl)
  omega

variable [DecidableEq K]

def insertRows (v : Axis V) (A : Matrix V V K) (o : Event V K) (L : List (Term V V K)) := do
  let C ← ref o.scope
  let h ← ref o.hub
  let d ← delta v false o
  let g ← someCells v C fun i => evalCell A L i h
  let f ← someCells v C fun i => evalCell A L h i
  let t ← Pulse.join d g
  let u ← Pulse.join f d
  let x ← Pulse.cons t L
  Pulse.cons u x

theorem size (v : Axis V) (A : Matrix V V K) (o : Event V K) (L : List (Term V V K)) :
    (insertRows v A o L).val.length = L.length+2 := rfl

theorem insert_le (v : Axis V) (A : Matrix V V K) (o : Event V K) (L : List (Term V V K)) :
    (insertRows v A o L).time ≤ 44 + 42*v.len + 2*o.scope.card*(11+L.length*26) := by
  have x := someCells_le v o.scope (fun i => eval_le A L i o.hub)
  have y := someCells_le v o.scope (fun i => eval_le A L o.hub i)
  have z := delta_time v false o
  simp only [insertRows,bind_time,ref_time,ref_val,Pulse.join,Pulse.cons]
  linarith

end
end FastLDMI.Thaw
