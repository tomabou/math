import FastLDMI.TS2.Select.Main
import FastLDMI.TS2.Chip.Limit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Refill

open Compress Projection
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {L : List (Fin m)} {v : Fin m → ℕ}

def value (Y : Record (Fin m) K) (v : Fin m → ℕ) (q i : Fin m) :=
  if i ∈ Y.indices ∧ Y.vector i q ≠ 0 then Compress.score v (Y.pick i)+1 else 0

def pay (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ) (q i : Fin m) := do
  let b ← Pulse.bit Y.indices i
  test b (fun _ => do
    let u ← cell Y.vector i q
    let z ← Pulse.fzero u
    test z (fun _ => ref 0) fun _ => do
      let d ← read Y.pick i
      let s ← Pulse.sumOn a d (read v)
      Pulse.plus s 1) (fun _ => ref 0)

theorem pay_val (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ) (q i : Fin m) :
    (pay a Y v q i).val = value Y v q i := by
  simp only [pay,bind_val,Pulse.bit,test_val,decide_eq_true_eq,cell_val,Pulse.fzero,ref_val,
    Pulse.read,Pulse.sumOn_val,Pulse.plus,value,Compress.score]
  split_ifs <;> grind

theorem pay_time (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ) (q i : Fin m) :
    (pay a Y v q i).time ≤ 32+a.len*19 := by
  have h := Pulse.sumOn_le a (Y.pick i) (f:=read v) (n:=3) (fun _ => le_rfl)
  simp only [pay,bind_time,Pulse.bit,test_time,cell_time,Pulse.fzero,ref_time,
    Pulse.read,Pulse.plus]
  split_ifs <;> omega

def better (v : Fin m → ℕ) (i j : Fin m) := do
  let y ← read v i
  let x ← read v j
  let c ← Pulse.le x y
  test c (fun _ => ref i) (fun _ => ref j)

def top (v : Fin m → ℕ) (q : Fin m) (L : List (Fin m)) := roll L ref q (better v)

theorem top_max (v : Fin m → ℕ) (q : Fin m) (x : k ∈ L) : v k ≤ v (top v q L).val := by
  induction L with
  | nil => simp at x
  | cons i L ih =>
    let t := (top v q L).val
    change v k ≤ v (better v i t).val
    simp only [better,bind_val,Pulse.read,Pulse.le,test_val,ref_val,decide_eq_true_eq]
    rcases List.mem_cons.mp x with rfl|o
    · split <;> omega
    have p : v k ≤ v t := ih o
    split <;> omega

def peak (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ) (q : Fin m) := do
  let x ← tab a (pay a Y v q)
  top x q a.indices

theorem peak_max (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ)
    (q i : Fin m) :
    value Y v q i ≤ value Y v q (peak a Y v q).val := by
  simp only [peak,bind_val,tab_val,pay_val]
  exact top_max _ _ (a.contains i)

end Refill

end
end FastLDMI.TS2
