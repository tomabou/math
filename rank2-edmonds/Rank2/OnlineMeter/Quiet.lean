import Rank2.OnlineMeter.Count
import Rank2.UniformForest.Neutral

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMeter
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s t p r v : ℕ} {Y : Memory m p} {S : Lane m p} {e : Departure S} {D : Swing e}


open Forest.BudgetCode Forest.Bfs.Device
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {x : A K} 

def Quiet (h : K → ℕ) (x : A K) (q : Code A B) := (q.run h x).peak = 0

namespace Quiet
variable {z q : Code A Index}

theorem add (hp : Quiet h x z) (hq : Quiet h x q) : Quiet h x (.plus z q) := by
  simp only [Quiet,Code.run,Run.bind_peak,Run.step,show (z.run h x).peak = 0 from hp,
    show (q.run h x).peak = 0 from hq,Nat.max_zero]

theorem sub (hp : Quiet h x z) (hq : Quiet h x q) : Quiet h x (.minus z q) := by
  simp only [Quiet,Code.run,Run.bind_peak,Run.step,show (z.run h x).peak = 0 from hp,
    show (q.run h x).peak = 0 from hq,Nat.max_zero]

theorem num (n : ℕ) : Quiet h x (.number n) := rfl

theorem mul (hp : Quiet h x z) (n : ℕ) : Quiet h x (scale z n) := by
  induction n with
  | zero => rw [scale];exact num _
  | succ n ih => rw [scale];exact ih.add hp

theorem list (t : I → Code A Index) (ht : ∀ i, Quiet h x (t i)) (l : List I) :
    Quiet h x (addList t l) := by
  induction l with
  | nil => rw [addList];exact num _
  | cons i l ih => rw [addList];exact (ht i).add ih

theorem flags [Fintype I] (z : I → Bool) : Quiet h x (BudgetCode.bits (A:=A) z) := by
  apply list
  intro i
  change Quiet h x (BudgetCode.unit (.flag (z i)))
  cases z i <;> rfl

theorem log (hp : Quiet h x z) (n : ℕ) : Quiet h x (logarithm z n) := by
  induction n with
  | zero => rw [logarithm];exact num _
  | succ n ih =>
    rw [logarithm]
    unfold Quiet at *
    simp only [Code.run,Run.bind_peak,Run.step,hp,Nat.max_zero,Nat.zero_max]
    split
    · rfl
    exact ih

theorem level (Y : Memory m p) (i : Fin m)
    (y : Both A (GroupWrite.Directory Y.nodes) K) :
    Quiet h y (atVertex Y i) := by
  unfold atVertex
  split
  · apply log; rfl
  exact num _

theorem rem (Y : Memory m p) : Quiet h x (BudgetCode.remainder Y) := by
  have hs := Nat.eq_zero_of_le_zero (GroupWrite.sizes_at h x Y).2.2
  unfold Quiet BudgetCode.remainder
  rw [Code.run,Run.bind_peak,hs,Nat.zero_max]
  exact list _ (fun i => (num _).sub (level Y i _)) _

theorem metric (Y : Memory m p) (f : Support m) : Quiet h x (scoreFrom Y f) :=
  ((((num _ |>.sub (flags _)).mul 4).add ((flags _).mul 2) |>.add (flags _)).add
    ((num _).sub (flags _))).add (rem Y)

theorem charge (D : Swing e) : Quiet h x (Meter.account D) :=
  (num _).add ((((flags _).mul 2).add ((flags _).mul 3)).add
    (((metric S.Y _).sub (metric D.Z _)).mul 13))

end Quiet

end Rank2.OnlineMeter

