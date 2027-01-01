import FastLDMI.Global.Feed.Pack
import FastLDMI.Redo.Pack

/-! # Converting list payloads to consecutive external columns -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Feed
open Delivery Pulse
noncomputable section

variable {V W K α σ : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W] [DecidableEq K]
    {Y : Finset V} {i : V} {j : W} {v : Axis V}
    {T : MM.Seed} {β γ M R m n a d e L δ : ℕ}
    {s t : Stage V K} {l r z : Pack V K} {H : List Tag} {S : Finset ℕ}
variable {u w : Packet α V K} {p q b : Stream α V K}
    {f : Emitter α V K σ} {x y : σ} {D E : List (V → K)}

def array (v : Axis V) (D : List (V → K)) := do
  let a ← vector D
  let _ ← ref D.length
  Pulse.flip (Redo.slots D.length) v (Matrix.of a)

def frame (D : List (V → K)) := (Matrix.of D.get)ᵀ

theorem array_val (v : Axis V) (D : List (V → K)) :
    (array v D).val = frame D := by simp [array,vector_val,frame]

theorem array_le (v : Axis V) (D : List (V → K)) :
    (array v D).time ≤ 4+D.length*7+1+(2+(6+v.len*(8+D.length*11))) := by
  simp only [array,bind_time,ref_time,ref_val,vector_time]
  have h := Pulse.flip_time (Redo.slots D.length) v (Matrix.of (vector D).val)
  rw [Redo.slots_len] at h
  exact Nat.add_le_add_left (Nat.add_le_add_left h _) _

def decode (v : Axis V) (A : Matrix V (Fin n) K) :=
  roll (Redo.slots n).indices (fun j => tab v (fun i => Pulse.cell A i j)) [] Pulse.cons

theorem decode_val (v : Axis V) (l : Pack V K) (D : List (V → K)) :
    (decode v (result l (frame D))).val = D.map (advance l) := by
  let Y := result l (frame D)
  have f (b : List (Fin D.length)) :
      (roll b (fun j => tab v (fun i => Pulse.cell Y i j)) [] Pulse.cons).val =
      b.map Y.col := by
    induction b with
    | nil => rfl
    | cons j b ih =>
      rw [List.map_cons,← ih]
      rfl
  rw [decode,f]
  change (List.finRange D.length).map (result l (frame D)).col = _
  rw [show (result l (frame D)).col = advance l ∘ D.get from funext (result_col l (frame D)),
    ← List.map_map]
  simp

theorem decode_le (v : Axis V) (A : Matrix V (Fin n) K) :
    (decode v A).time ≤ 3+n*((4+v.len*11)+5+6) := by
  conv_rhs => rw [← Redo.slots_len n]
  refine roll_le _ _ _ ?_ (fun _ _ => le_rfl)
  intro j; exact tab_le v (n:=7) (fun i => le_rfl)

end
end FastLDMI.Global.Feed
