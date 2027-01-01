import FastLDMI.TS2.Front.Filter

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

def save (e : Fin m → V) (r : Report K m n) (i : Fin m) (P : Picks V K n) := do
  let b ← read r.2.1.1 i
  test b (fun _ => do
    let h ← read e i
    let z ← tab (Strip.fin n) fun j => cell r.1 j i
    let u ← Pulse.join h z
    cons u P) (fun _ => ref P)

theorem save_time (e : Fin m → V) (r : Report K m n) (i : Fin m) (P : Picks V K n) :
    (save e r i P).time ≤ 25+11*n := by
  have v := tab_le (Strip.fin n) (p:=fun j => cell r.1 j i) (n:=7)
    (fun _ => le_rfl)
  rw [Strip.fin_len] at v
  simp only [save,bind_time,Pulse.read,test_time,ref_time,Pulse.join,Pulse.cons]
  split <;> omega

theorem save_val (e : Fin m → V) (r : Report K m n) (i : Fin m) (P : Picks V K n) :
    (save e r i P).val = if r.2.1.1 i then node e r i::P else P := by
  simp only [save,bind_val,test_val,Pulse.read,ref_val];rfl

def collect (e : Fin m → V) (r : Report K m n) := do
  let f ← Pulse.fst r
  let g ← Pulse.snd r
  let d ← Pulse.fst g
  let j ← Pulse.fst d
  roll (Strip.fin m).indices ref [] (save e r)

theorem collect_time (e : Fin m → V) (r : Report K m n) :
    (collect e r).time ≤ 15+m*(32+11*n) := by
  have v := roll_le (Strip.fin m).indices (p:=ref) [] (save e r) (n:=1) (fun _ => le_rfl)
    (save_time e r)
  rw [show (Strip.fin m).indices.length = m from Strip.fin_len m] at v
  simp only [collect,bind_time,Pulse.fst,Pulse.snd]
  linarith

theorem collect_val (e : Fin m → V) (r : Report K m n) :
    (collect e r).val = chosen e r := by
  change (roll (List.finRange m) ref [] (save e r)).val = _
  rw [chosen,roll_val]
  induction List.finRange m with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldr_cons,ih,ref_val,save_val,List.filter_cons]
    split <;> rfl

end Front

end
end FastLDMI.TS2
