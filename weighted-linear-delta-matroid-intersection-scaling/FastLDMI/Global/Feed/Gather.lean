import FastLDMI.Global.Feed.Split

/-! # Linear concatenation and splitting of packet payloads -/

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

def gather (p : Stream α V K) :=
  roll p (fun u => ref u.2) [] River.chain

theorem gather_val (p : Stream α V K) : (gather p).val = flat p := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    change (River.chain u.2 (gather p).val).val = _
    rw [River.chain_val,ih]
    rfl

theorem gather_le (p : Stream α V K) :
    (gather p).time ≤ 3+p.length*10+size p*12 := by
  induction p with
  | nil => exact le_rfl
  | cons u p ih =>
    change 4+1+1+(gather p).time+1+(River.chain u.2 (gather p).val).time ≤ _
    rw [List.length_cons,size_cons]
    have := River.chain_time u.2 (gather p).val
    omega

def peel {A B : Type} : List A → List B → Pulse (List B × List B)
  | [],l => do
    let _ ← ref false
    Pulse.join [] l
  | _::u,l => do
    let _ ← ref true
    let _ ← ref u
    inspect l (fun _ => Pulse.join [] []) (fun i w => do
      let z ← peel u w
      let b ← Pulse.fst z
      let c ← Pulse.cons i b
      let d ← Pulse.snd z
      Pulse.join c d)

theorem peel_val {A B : Type} (p : List A) (f : A → B) (l : List B) :
    (peel p (p.map f ++ l)).val = (p.map f,l) := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    rw [List.map_cons,List.cons_append,peel]
    simp only [inspect,bind_val,ih,Pulse.fst,Pulse.snd,Pulse.cons,Pulse.join]

theorem peel_le {A B : Type} (p : List A) (l : List B) :
    (peel p l).time ≤ 6+p.length*25 := by
  induction p generalizing l with
  | nil => exact le_rfl
  | cons u p ih =>
    cases l with
    | nil => change 10 ≤ 6+(_+1)*25; omega
    | cons i l =>
      simp only [peel,bind_time,ref_time,inspect,Pulse.fst,Pulse.snd,Pulse.join,
        Pulse.cons,List.length_cons]
      have := ih l; omega

end
end FastLDMI.Global.Feed
