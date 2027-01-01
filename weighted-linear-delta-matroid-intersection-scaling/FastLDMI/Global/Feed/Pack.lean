import FastLDMI.Global.Feed.Gather

/-! # Restoring packet boundaries after block delivery -/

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

def pack : Stream α V K → List (V → K) → Pulse (Stream α V K)
  | [],_ => do
    let _ ← ref false
    ref []
  | u::p,l => do
    let _ ← ref true
    let t ← ref u
    let _ ← ref p
    let i ← Pulse.fst t
    let b ← Pulse.snd t
    let z ← peel b l
    let r ← Pulse.fst z
    let w ← Pulse.snd z
    let s ← Pulse.join i r
    let q ← pack p w
    Pulse.cons s q

theorem pack_val (p : Stream α V K) (l : Pack V K) :
    (pack p ((flat p).map (advance l))).val = forward l p := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    change (pack (u::p) ((u.2 ++ flat p).map (advance l))).val = _
    rw [List.map_append,pack]
    simp only [bind_val,ref_val,Pulse.fst,Pulse.snd,peel_val,Pulse.join,Pulse.cons,ih]
    rfl

theorem pack_le (p : Stream α V K) (D : List (V → K)) :
    (pack p D).time ≤ 3+p.length*40+size p*25 := by
  induction p generalizing D with
  | nil => exact le_rfl
  | cons u p ih =>
    simp only [pack,bind_time,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.join,Pulse.cons,
      List.length_cons,size_cons]
    have := peel_le u.2 D
    have := ih (peel u.2 D).val.2
    omega

end
end FastLDMI.Global.Feed
