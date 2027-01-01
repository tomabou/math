import FastLDMI.External.Thin

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def column (w : Axis W) (E : Matrix W V K) (M : Matrix V V K) (k : V) := do
  let a ← tab w (fun i => cell E i k)
  let b ← read M k
  Pulse.join a b

def gather (v : Axis V) (w : Axis W) (C : Finset V) (E : Matrix W V K)
    (M : Matrix V V K) := do
  let l ← collect v C
  roll l (column w E M) [] Pulse.cons

def part (E : Matrix W V K) (M : Matrix V V K) (k : V) : Term V W K :=
  (fun i => E i k,M k)

theorem gather_val (v : Axis V) (w : Axis W) (C : Finset V) (E : Matrix W V K)
    (M : Matrix V V K) :
    (gather v w C E M).val = (listing v C).map (part E M) := by
  rw [gather,bind_val,roll_val,listing]
  generalize (collect v C).val = l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (List.cons (part E M i)) ih

theorem gather_count (v : Axis V) (w : Axis W) (C : Finset V) (E : Matrix W V K)
    (M : Matrix V V K) :
    (gather v w C E M).val.length = C.card := by rw [gather_val,List.length_map,len]

theorem gather_effect (v : Axis V) (w : Axis W) (C : Finset V) (E : Matrix W V K)
    (M : Matrix V V K) (i : W) (j : V) :
    effects (gather v w C E M).val i j = ∑ k ∈ C, E i k * M k j := by
  rw [gather_val,effects,List.map_map,← List.sum_toFinset _ (uniq v C),toFin,Matrix.sum_apply]
  rfl

theorem gather_le (u : Rate v w G K C D n β) (c : ℕ) (E : Matrix W V K) (M : Matrix V V K) :
    (gather v w C E M).time ≤ 130 * unit c β n C D := by
  have p (j : V) : (column w E M j).time ≤ 14+w.len*11 := by
    simp only [column,bind_time,Pulse.read,Pulse.join]
    have := tab_le w (p:=fun i => cell E i j) (n:=7) (fun _ => le_rfl)
    omega
  rw [gather,bind_time]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right (collect_le ..) _)
    (roll_le (m:=5) (listing v C) [] Pulse.cons p (fun _ _ => le_rfl)))
  rw [len]
  apply le_trans _ (Nat.mul_le_mul_left _ (u.data c))
  have := u.size.ground
  have := u.size.rows
  have := u.size.positive
  have := u.size.nontrivial
  nlinarith


end
end FastLDMI.External
