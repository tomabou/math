import Rank2.OnlineStart.Launch

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

def allowance (m : ℕ) := 1000000*(m+1)*limit (m+1)^3

theorem reserve (m : ℕ) :
    cost m + 12 ≤ 1000*(m*m) + allowance m := by
  have h₁ : Ports.budget m ≤ 500*(m*m)+1000*(m+1) := by
    unfold Ports.budget Ports.fee Ports.capFee Ports.summarizing Capped.Cost UniformDense.fillW
    dsimp only
    ring_nf
    omega
  have h₂ : OnlineLocal.price (m+1) ≤ 512*(m+1) := by
    unfold OnlineLocal.price OnlineLocal.Sparse.levels
    have := Nat.log_le_self 2 (m+1+1)
    omega
  have h₃ : Queue.charge m ≤ 1000*(m+1)*(1+levels m)^2 := by
    unfold Queue.charge Navigation.charge Navigation.ladderW UniformDense.fillW
    ring_nf at h₂ ⊢
    omega
  have h₄ : 1+levels m = limit (m+1) := by
    unfold levels Rank2.width limit
    rw [Nat.add_comm 1 m];omega
  have h₅ : (m+1)*1 ≤ (m+1)*limit (m+1)^3 := by
    apply Nat.mul_le_mul_left; have : 0 < limit (m+1) := by unfold limit;omega
    exact pow_pos this _
  have h₆ : 1000*(m+1)*limit (m+1)^2 ≤ 1000*(m+1)*limit (m+1)^3 := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by unfold limit;omega) (by decide)
  rw [h₄] at h₃
  simp only [Nat.mul_assoc] at h₃ h₆
  unfold cost allowance
  rw [Nat.mul_assoc 1000000]
  omega

end Rank2.OnlineStart

