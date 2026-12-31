import Rank2.Forest.QueueScreen

/-! A charged plan for the ordered component scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace QueueOrder

variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {m p : ℕ} {Y : Memory m p}

def plan (o : Ballot Y) (single : Bool) (k : ℕ) : Select A (List Y.nodes) :=
  (bypass o single).bind fun stop =>
    if stop then .label []
    else .keep (GroupWrite.sizes Y)
      ((schedule o k).bind fun l => .send l .fst)

def price (m : ℕ) := 32*m*levels m

theorem planned (g : Gauge K) (x : A K) (o : Ballot Y) (single : Bool) (k : ℕ) :
    Selects g (plan o single k) x (Ready Y (o.pending single k)) (price m) 0 := by
  refine ((bypass_ok g x o single).bind
    (v:=11*m + (levels m*m*6 + m*11)) (b:=0) ?_).weaken ?_ le_rfl
  · intro stop hs
    split
    · next he =>
      rw [Ballot.pending,ite_eq_left (hs.mp he)]
      exact Selects.label (by simp [Ready])
    next he =>
    rw [Ballot.pending,ite_eq_right (mt hs.mpr he)]
    refine Arrives.keep (GroupWrite.sizes_ok g x Y)
      (Arrives.bind (b:=0) (v:=0) (scheduled g x o k) ?_)
    rintro l _ ⟨hl,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨hl,rfl⟩
  have hv : m ≤ m*levels m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold price
  ring_nf at hv ⊢
  omega

end QueueOrder
end Rank2.Forest
