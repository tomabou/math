import NR15.Tenure.Latest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments.Stack
open NR53 NR15.Tenure Finset
variable {d i j l k m s : ℕ} {E : Mem ℕ}


def empty : Mem ℕ := fun _ => 0
def push (E : Mem ℕ) (i : ℕ) : Mem ℕ := store E i 0
def pop (E : Mem ℕ) (i : ℕ) : Mem ℕ := store (push E i) (i+1) (E (i+1)+1)
def direct (E : Mem ℕ) : Mem ℕ := store E 0 (E 0+1)

@[simp] theorem push_here (E : Mem ℕ) (i : ℕ) : push E i i = 0 := store_same ..
theorem push_else (E : Mem ℕ) (h : j ≠ i) : push E i j = E j := store_other _ _ h

@[simp] theorem pop_here (E : Mem ℕ) (i : ℕ) : pop E i i = 0 :=
  (store_other _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))).trans (push_here _ _)
@[simp] theorem pop_next (E : Mem ℕ) (i : ℕ) : pop E i (i+1) = E (i+1)+1 := store_same ..
theorem pop_else (E : Mem ℕ) (p : j ≠ i) (q : j ≠ i+1) : pop E i j = E j :=
  (store_other _ _ q).trans (push_else _ p)
@[simp] theorem direct_here (E : Mem ℕ) : direct E 0 = E 0+1 := store_same ..
theorem direct_else (E : Mem ℕ) (h : j ≠ 0) : direct E j = E j := store_other _ _ h

@[simp] theorem pool_empty (d : ℕ) : pool d empty = 0 := by simp [pool,empty]
theorem pool_store (E : Mem ℕ) (h : i < d) (x : ℕ) :
    pool d (store E i x) + E i = pool d E + x := by
  have a : (∑ j ∈ range d, (store E i x j + if j = i then E i else 0)) =
      ∑ j ∈ range d, (E j + if j = i then x else 0) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases e : j = i
    · simp [e,Nat.add_comm]
    simp [store_other E x e,e]
  simpa [sum_add_distrib,h,pool] using a

theorem pool_push (E : Mem ℕ) (h : i ≤ d) :
    pool (d+2) (push E i) + E i = pool (d+2) E :=
  (pool_store E (i:=i) (d:=d+2) (by omega) 0).trans (Nat.add_zero _)

theorem pool_pop (E : Mem ℕ) (h : i ≤ d) :
    pool (d+2) (pop E i) + E i = pool (d+2) E + 1 := by
  have a := pool_store (push E i) (i:=i+1) (d:=d+2) (by omega) (E (i+1)+1)
  rw [push_else _ (show i+1 ≠ i by omega)] at a
  have b := pool_push E h
  unfold pop
  omega

theorem pool_direct (E : Mem ℕ) (d : ℕ) :
    pool (d+2) (direct E) = pool (d+2) E + 1 := by
  have a := pool_store E (i:=0) (d:=d+2) (by omega) (E 0+1)
  unfold direct
  omega

theorem le_pool (E : Mem ℕ) (h : i < d+2) : E i ≤ pool (d+2) E :=
  Nat.le.intro (by
    have a := pool_store E h 0
    rw [Nat.add_comm,Nat.add_zero] at a
    exact a)

def Safe (d age : ℕ) (E : Mem ℕ) := pool (d+2) E ≤ (d+3)*age
theorem Safe.get (q : Safe d m E) (h : i < d+2) : E i ≤ (d+3)*m :=
  (le_pool _ h).trans q
@[simp] theorem Safe.empty (d m : ℕ) : Safe d m Stack.empty := by simp [Safe]

end NR15.Payments.Stack

