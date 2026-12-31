import Rank2.OnlineLoop.PassFee

/-! The internal basis of the work accounting can be enlarged by one
logarithmic factor before entry. The bound is independent of the
current lane, the branch taken and the number of moves so far. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

open Movement UniformDense

def threshold (m c t : ℕ) := 1048576*(limit (m+1)+c+t+1)

def factor (c t : ℕ) := 100000000000*(c+t+1)

theorem room (h : factor c t*span m ≤ N) :
    16*threshold m c t ≤ N := by
  apply le_trans _ h
  have hp := span_pos m
  have hh := Nat.le_mul_of_pos_right (c+t+1) hp
  have hp' := Nat.le_mul_of_pos_left (span m) (show 0 < c+t+1 by omega)
  unfold factor threshold
  rw [Nat.mul_assoc]
  unfold OnlinePhase.span at hp hp' hh ⊢
  omega

theorem ranges (m c t : ℕ) :
    c ≤ threshold m c t ∧ before c t ≤ threshold m c t ∧ 160 ≤ threshold m c t := by
  unfold before threshold
  omega

theorem batch_ok {l : ℕ} (h : 16*(1048576*(l+c+t+1)) ≤ N) :
    OnlineSecant.Budget (1048576*(l+c+t+1)) (t+140) l l N := by
  constructor
  · omega
  · linarith
  · apply le_trans _ h
    linarith

theorem sufficient (h : 16*threshold m c t ≤ N) :
    Enough m 16 t 144 (threshold m c t) N := by
  have hq : limit m ≤ limit (m+1) := limit_mono (Nat.le_succ m)
  have h₁ : Rates.fuel m = limit (m+1) := by
    unfold Rates.fuel levels width limit
    rw [Nat.add_comm 1 m]
  have h₂ : OnlineLocal.price m = 128*limit (m+1) := rfl
  unfold threshold at *
  refine ⟨?_,?_,?_,?_⟩
  · unfold Inspect.required Inspect.Files.size
    omega
  · omega
  · unfold trialCost
    rw [h₂]
    omega
  · rw [h₁]
    rw [show Movement.rate 16 t+64+2+2+4 = t+140 from by
      unfold Movement.rate Inspect.Files.size;omega]
    exact batch_ok h

/-- Only the actual numerical arguments to the two evaluators have
to be built. The two bounds used solely in proofs are erased. -/
def rating (m c t : ℕ) : Run (ℕ × ℕ) :=
  let z := OnlineMeter.digits (m+1)
  let h := z.val+2
  .step (1048576*(h+c+t+1),1048576000*(m+1)*(h*h*h)+1048576*(t+1))
    (z.work+512)

theorem rating_ok (m c t : ℕ) :
    Post (rating m c t) (1024*(m+1)) 0
      (fun z => z.1=threshold m c t ∧ z.2=settlementFee m t) := by
  have h := OnlineMeter.digits_ok (m+1)
  refine ⟨?_,?_,le_rfl⟩
  · simp only [rating,Run.step,h.val,threshold,settlementFee,limit,pow_succ,pow_zero,one_mul,
      and_self]
  · have h₁ := Nat.log_le_self 2 (m+1)
    have h₂ := h.work
    unfold limit at h₂
    change (OnlineMeter.digits (m+1)).work+512 ≤ _
    omega

def tailFee (m t b : ℕ) := settlementFee m t+updateFee m t+b+t+128

theorem passRoom (m c t b : ℕ) :
    1+passFee m t 16+2+tailFee m t b+1+1024*(m+1)+1 ≤ factor c t*per m+b := by
  have h₁ := amount m t
  have h₂ : 1048576000*(m+1)*limit (m+1)^3 ≤ 1048576000*per m := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (per_pow m (k:=3) (by decide))
  have h₃ := per_pos m
  have h₄ := Nat.le_mul_of_pos_right (t+1) (show 0 < per m by omega)
  have h₆ := Nat.le_mul_of_pos_left (per m) (show 0 < t+1 by omega)
  have h₅ := Nat.mul_le_mul_right (per m) (show t+1 ≤ c+t+1 by omega)
  unfold tailFee settlementFee updateFee factor
  rw [Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc 100000000000]
  omega

end Rank2.OnlineLoop
