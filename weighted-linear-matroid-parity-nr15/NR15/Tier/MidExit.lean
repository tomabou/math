import NR15.Tier.MidClock
/-! The stopping and storage bounds do not require a nonempty
residual. No count computed in the tail is fed to the machine. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mid
open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {σ δ : ℝ}
  {t : Stage F} {h b q f n d k l g u a j m : ℕ}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {B C : Counts}

variable {S Z : Type} {r : Engine F S Z}
namespace Engine

def count (n : ℕ) (t : Stage F) := roundsCap t.rows (radius t) n
def terminal (r : Engine F S Z) (n : ℕ) (t : Stage F) (x : Digit.Frame F) :=
  r.finish t (r.clock t x (count n t))

theorem enter (a : Summit.Exit F σ) (t : Stage F) : Launch t (a.last t) a.small :=
  ⟨a.state _,a.short _,a.past _,a.done _⟩

variable {x : Digit.Frame F} (e : Runs r n) (z : Launch t x n)
local notation "R" => radius t
local notation "U" => t.read x
local notation "c" => r.clock t x
local notation "B" => spanCap t.rows R n
local notation "f" => r.factor t
include e z

theorem visited (i : ℕ) : r.valid t (c i) := (trace e z i).1

theorem final : Station.Starts t (r.terminal n t x) R (span t) (cutoff R) := by
  obtain ⟨v,C,u,a,l,k,g,w,m,_⟩ := trace e z (count n t)
  obtain ⟨_,y⟩ := z.past
  have b := paid_bound R (Nat.succ_pos _) (radius_bound t).1 (e.factor t) y
    (initial_bound x z.trimmed) z.tiny w
  have s : ¬large r t (c (count n t)) := fun h => b.1.not_ge (m h)
  obtain ⟨i,j,_,h⟩ := e.complete t _ v s
  refine ⟨shape t,i,?_,_,Tail.chain (Tail.chain y w.ledger.history.prefix) h⟩
  rw [terminal,j]
  exact le_of_not_gt s

theorem pay (i : ℕ) :
    r.used t x i ≤ R*R*R + 500000*(f+1)*R*R*B := by
  obtain ⟨_,C,u,a,l,k,g,w,_,d⟩ := trace e z i
  obtain ⟨_,y⟩ := z.past
  have b := paid_bound R (Nat.succ_pos _) (radius_bound t).1 (e.factor t) y
    (initial_bound x z.trimmed) z.tiny w
  exact le_trans (Nat.le_add_right _ _) (d.trans (Nat.add_le_add_left b.2 _))

def capacity (t : Stage F) (n total : ℕ) :=
  600000*(total+1)*radius t*radius t*spanCap t.rows (radius t) n

theorem paid :
    ∑ i ∈ range (count n t), (R*R+r.fuel t (c i)) ≤ capacity t n f := by
  have p : R ≤ B := (Nat.le_mul_of_pos_left _ (by omega : 0 < n+2)).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  have b : 1 ≤ B := (show 1 ≤ R from Nat.succ_pos _).trans p
  have y := Nat.mul_le_mul_left (R*R) p
  have q := Nat.mul_le_mul_left (R*R) b
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  apply (Nat.add_le_add_left (pay e z _) _).trans
  unfold count roundsCap capacity
  linarith only [y,q,Nat.zero_le (f*R*R*B),Nat.zero_le (R*R*B)]

end Engine
end NR15.Mid
