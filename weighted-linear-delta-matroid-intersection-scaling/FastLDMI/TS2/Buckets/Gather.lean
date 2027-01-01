import FastLDMI.TS2.Buckets.Spread

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Compress
noncomputable section
namespace Buckets

open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le restrict_val restrict_time)
variable {V : Type} [DecidableEq V] {n l j k : ℕ} {L M : List V}
    {w : V → ℕ} {D : Finset V} {x y : V} {d : Axis V}


variable {b : Box V n}

def join (x y : List V) := roll x ref y cons

theorem join_val (x y : List V) : (join x y).val = x ++ y := by
  induction x with
  | nil => rfl
  | cons h t ih =>
    change h::(join t y).val = _
    rw [ih];rfl

theorem join_time (x y : List V) : (join x y).time ≤ 3+x.length*12 :=
  roll_le (n:=1) (m:=5) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

def gather (b : Box V n) : ∀ k, k ≤ n → Pulse (List V)
  | 0, _ => do
      let _ ← Pulse.lt 0 0
      ref []
  | k+1, h => do
      let _ ← Pulse.lt 0 (k+1)
      let _ ← Pulse.minus (k+1) 1
      let y ← gather b k (Nat.le_of_lt h)
      let x ← read b ⟨k,h⟩
      join x y

theorem gather_step (b : Box V n) (h : k+1 ≤ n) :
    (gather b (k+1) h).val = b ⟨k,h⟩ ++ (gather b k (Nat.le_of_lt h)).val := by
  rw [gather]
  simp only [bind_val,Pulse.read,join_val]

theorem gather_time (b : Box V n) (h : k ≤ n) :
    (gather b k h).time ≤ 5+k*18+(gather b k h).val.length*12 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have r := ih (Nat.le_of_lt h)
    have j := join_time (b ⟨k,h⟩) (gather b k (Nat.le_of_lt h)).val
    rw [gather_step,gather]
    simp only [bind_time,Pulse.lt,Pulse.minus,Pulse.read,List.length_append]
    omega

structure Sequence (L : List V) (w : V → ℕ) (k : ℕ) (M : List V) : Prop where
  uniq : M.Nodup
  sorted : M.Pairwise fun i j => w j ≤ w i
  support : ∀ i, i ∈ M ↔ i ∈ L ∧ w i < k

theorem gather_ok (u : L.Nodup) (w : V → ℕ) (h : k ≤ n) :
    Sequence L w k (gather (bins n L w).val k h).val := by
  induction k with
  | zero => exact ⟨List.nodup_nil,List.Pairwise.nil,fun i => by simp [gather]⟩
  | succ k ih =>
    have v := ih (Nat.le_of_lt h)
    rw [gather_step,bins_val]
    have q : ∀ i, i ∈ L.filter (fun i => w i == k) ↔ i ∈ L ∧ w i = k := by simp
    constructor
    · apply List.nodup_append.mpr
      refine ⟨u.filter _,v.uniq,?_⟩
      intro i m j n e
      have p := (q i).mp m
      have r := (v.support j).mp n
      exact (ne_of_lt r.2) ((congrArg w e.symm).trans p.2)
    · apply List.pairwise_append.mpr
      refine ⟨List.Pairwise.imp_of_mem (fun {i j} m u _ => ?_) (u.filter _),v.sorted,?_⟩
      · rw [((q i).mp m).2,((q j).mp u).2]
      intro i m j u
      rw [((q i).mp m).2]
      exact ((v.support j).mp u).2.le
    intro i
    rw [List.mem_append,v.support,q]
    grind

end Buckets

end
end FastLDMI.TS2
