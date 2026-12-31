import Rank2.Forest.BudgetNat

/-! Find the level of each vertex by inspecting the size counter
of its component at descending powers of two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace BudgetCode
open Bfs.Device
variable {A : Wire} {I K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {w v a b m : ℕ}
    {p q : Code A Index}

def logarithm (p : Code A Index) : ℕ → Code A Index
  | 0 => .number 0
  | k+1 => .cond (.le (.number (2^(k+1))) p) (.number (k+1)) (logarithm p k)

theorem log_ok (hp : Meets (p.run (height g) x) a w 0) (k : ℕ)
    (ha : Nat.log 2 a ≤ k) :
    Meets ((logarithm p k).run (height g) x) (Nat.log 2 a) (k*(w+3)+1) 0 := by
  induction k with
  | zero =>
    rw [logarithm,Nat.zero_mul,Nat.zero_add,show Nat.log 2 a = 0 by omega]
    exact numeral g x _
  | succ k ih =>
    rw [logarithm,Nat.succ_mul]
    refine (cond_meets (w':=k*(w+3)+1) (b':=0)
      (le (numeral g x (2^(k+1))) hp) ?_).weaken (by omega) le_rfl
    by_cases hh : 2^(k+1) ≤ a
    · have he := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
      rw [ite_eq_left (decide_eq_true hh),Nat.le_antisymm ha he]
      exact (numeral g x _).weaken (by omega) le_rfl
    rw [ite_eq_right (by simpa using hh : ¬decide (2^(k+1) ≤ a) = true)]
    exact ih (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) (lt_of_not_ge hh)))

variable {r : ℕ}

def atVertex (Y : Memory m r) (i : Fin m) :
    Code (Both A (GroupWrite.Directory Y.nodes)) Index :=
  if hi : Y.forest.active i then
    logarithm (.atIdx .snd (Y.cover.owner i hi)) (levels m)
  else .number 0

theorem atVertex_ok (g : Gauge K) (x : A K) (Y : Memory m r) (i : Fin m) :
    Meets ((atVertex (A:=A) Y i).run (height g) (x,GroupWrite.size Y))
      (Y.level i) (levels m*5+1) 0 := by
  unfold atVertex Memory.level
  split
  · next hi =>
    refine log_ok (w:=2) ⟨rfl,le_rfl,le_rfl⟩ _ ?_
    exact Nat.le_succ_of_le (Nat.log_mono_right ((Charge.count_le _).trans (Nat.le_add_left ..)))
  · exact (numeral g _ 0).weaken (by omega) le_rfl

def remainder (Y : Memory m r) : Code A Index :=
  .keep (GroupWrite.sizes Y) (sum fun i => .minus (.number (Nat.log 2 m)) (atVertex Y i))

theorem remainder_ok (g : Gauge K) (x : A K) (Y : Memory m r) :
    Meets ((remainder Y).run (height g) x) (∑ i, (Nat.log 2 m - Y.level i))
      (20*m*levels m+1) 0 := by
  have h := summed (fun i => minus (numeral g _ (Nat.log 2 m)) (atVertex_ok g x Y i))
  rw [Fintype.card_fin] at h
  refine (keep_meets (GroupWrite.sizes_ok g x Y) h).weaken ?_ le_rfl
  have h₁ : m ≤ m*levels m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  ring_nf at h₁ ⊢
  omega

end BudgetCode
end Rank2.Forest
