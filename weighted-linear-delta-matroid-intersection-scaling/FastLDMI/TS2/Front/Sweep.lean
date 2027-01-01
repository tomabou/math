import FastLDMI.TS2.Front.One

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

def labels (P : Picks V K n) := roll P Pulse.fst [] cons

theorem labels_val (P : Picks V K n) : (labels P).val = P.map Prod.fst := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    change x.1::(labels P).val = _
    rw [ih];rfl

theorem labels_time (P : Picks V K n) : (labels P).time ≤ 3+P.length*13 :=
  roll_le (n:=2) (m:=5) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

def sweep (s : Seed) (A : Matrix V (Fin n) K) : ℕ → List V → Pulse (Picks V K n)
  | 0,_ => do
    let _ ← ref true
    ref []
  | m+1,L => do
    let _ ← ref false
    let u ← ref L.isEmpty
    test u (fun _ => ref []) fun _ => do
      let b ← Strip.split n L
      let h ← Pulse.fst b
      let t ← Pulse.snd b
      let _ ← Pulse.minus (m+1) 1
      let P ← sweep s A m t
      let z ← labels P
      let y ← Buckets.join h z
      one s A y

theorem sweep_empty (s : Seed) (A : Matrix V (Fin n) K) (m : ℕ) :
    (sweep s A m []).val = [] ∧ (sweep s A m []).time ≤ 8 := by
  cases m <;> exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

theorem sweep_step (s : Seed) (A : Matrix V (Fin n) K) (t : L ≠ []) (m : ℕ) :
    let F := sweep s A m (L.drop n)
    let G := one s A (L.take n ++ F.val.map Prod.fst)
    (sweep s A (m+1) L).val = G.val ∧
      (sweep s A (m+1) L).time ≤ F.time + G.time + 60+50*n+13*F.val.length := by
  let F := sweep s A m (L.drop n)
  have x := Strip.split_time n L
  have y := labels_time F.val
  have z := Buckets.join_time (L.take n) (F.val.map Prod.fst)
  have l : (L.take n).length ≤ n := by simp [List.length_take]
  unfold F at *
  rw [sweep]
  simp only [bind_time,bind_val,test_time,test_val,ref_time,ref_val,List.isEmpty_eq_false_iff.mpr t,
    Bool.false_eq_true,if_false,Strip.split_val,Pulse.snd,Pulse.fst,Pulse.minus,
    Nat.add_sub_cancel,labels_val,Buckets.join_val]
  exact ⟨trivial,by omega⟩

end Front

end
end FastLDMI.TS2
