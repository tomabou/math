import Rank2.Forest.BudgetCarry
import Rank2.UniformForest.RootSweep

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMeter
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s t p r v : ℕ} {Y : Memory m p} {S : Lane m p} {e : Departure S} {D : Swing e}


def digits (n : ℕ) : Run ℕ :=
  if h : 2 ≤ n then
    let r := digits (n/2)
    .step (r.val+1) (r.work+16)
  else .step 0 8
termination_by n
decreasing_by omega

theorem digits_ok (n : ℕ) :
    Post (digits n) (16*limit n) 0 (· = Nat.log 2 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [digits]
    split
    · next h =>
      have hf := ih (n/2) (by omega)
      have hh := Nat.log_of_one_lt_of_le (by decide : 1 < 2) h
      refine ⟨?_,?_,le_rfl⟩
      · exact (congrArg (·+1) hf.val).trans hh.symm
      have hw := hf.work
      dsimp only [Run.step]
      unfold limit at *
      omega
    · next h =>
      refine ⟨(Nat.log_of_lt (by omega)).symm,?_,le_rfl⟩
      change 8 ≤ 16*limit n;unfold limit;omega

def fold (f : Fin m → Run ℕ) : ∀ k : ℕ, k ≤ m → Run ℕ
  | 0,_ => .step 0 8
  | k+1,h =>
    let v := f ⟨k,h⟩
    let r := fold f k (by omega)
    .step (r.val+v.val) (r.work+v.work+16)

theorem fold_ok (f : Fin m → Run ℕ) (g : Fin m → ℕ) (w : ℕ)
    (h : ∀ i, Post (f i) w 0 (· = g i)) :
    Post (fold f m le_rfl) (m*(w+16)+8) 0 (· = ∑ i, g i) := by
  suffices ∀ k (hk : k ≤ m), Post (fold f k hk) (k*(w+16)+8) 0
      (· = ∑ i ∈ Measure.before m k,g i) by simpa using this m le_rfl
  intro k hk
  induction k with
  | zero => simp [fold,Run.step];exact ⟨rfl,le_rfl,le_rfl⟩
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    have hv := ih (by omega)
    refine ⟨?_,?_,by rw [fold];exact le_rfl⟩
    · rw [show Measure.before m (k+1) = _ from Measure.advance i,
        Finset.sum_insert (Measure.prior i),fold]
      change (fold f k _).val + (f i).val = _
      rw [hv.val,(h i).val,Nat.add_comm]
    · rw [fold,Nat.succ_mul]
      change (fold f k _).work + (f i).work + 16 ≤ _
      have := hv.work
      have := (h i).work
      omega

end Rank2.OnlineMeter

