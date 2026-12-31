import Rank2.OnlineStrips.Post

/-! The row and pivot setup dominates all balanced data preparation
up to one logarithm. Empty original dimensions are handled explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

def fuel (m c : ℕ) := c+4096*limit (32*m)+8192

def total (m n : ℕ) :=
  4+((1+Delivery.groupFee m n+2)+(7+Packet.units m n+1)+1)+1

def delta (m : ℕ) := 4096+64*limit (32*m)

theorem sufficient (m n : ℕ) (h : n ≤ 2*m) :
    total m n + 512*(m+1) + 1 ≤ 2048+delta m*(m*(n+1)) := by
  by_cases hz : m=0
  · subst m
    have : n=0 := by omega
    subst n
    decide
  have hu : m+1 ≤ 2*m := by omega
  have hl : limit m ≤ limit (2*m) := limit_mono (by omega)
  have hv : limit (2*m) ≤ limit (32*m) := limit_mono (by omega)
  have h₁ : limit (2*m)*(m+1)*(n+1) ≤ limit (32*m)*(2*m)*(n+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hv hu)
  have h₂ : limit m*(m+1) ≤ limit (32*m)*(2*m) := Nat.mul_le_mul (hl.trans hv) hu
  unfold total Delivery.groupFee Balanced.fee Delivery.cost Packet.units delta
  nlinarith [Nat.zero_le (m*n),Nat.zero_le (limit (32*m)*m*n)]

theorem sufficient_rate (m c : ℕ) : turns m c + 1 + delta m ≤ fuel m c := by
  unfold fuel turns delta
  omega

variable [Fintype I] [Address I] [Listing I]

@[macro_inline] def reserveEC (A : Wire) (m : ℕ) (hf : Listing.fee I ≤ 40) (hc : 64 ≤ c) :
    EC (Curtain.reserve A m I) c 4 := by
  exact EC.keep (EC.tab (fun _ => EC.tab (fun _ => EC.flag false (by omega))
    (by omega)) (by change Listing.fee I+1+1+1 ≤ c;omega)) EC.fst

omit [Address I] [Listing I] in
theorem reserve_lower (A : Wire) (m : ℕ) :
    AtLeast (Curtain.reserve A m I) (m*(Fintype.card I+1)) := by
  intro K _ _ f x
  simp only [Curtain.reserve,Code.run,Run.bind_work,Run.step,
    Run.tab,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  nlinarith

end Rank2.OnlineStrips
