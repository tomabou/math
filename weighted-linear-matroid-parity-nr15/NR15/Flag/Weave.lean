import NR15.Flag.CrossPriced
import NR15.Flag.CrossActive
/-! Consecutive stages use exactly the previous output as their
current packet. Address thresholds separate old from new names.
Only the input packet of a subinterval is charged for initialization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Weave
open NR53 NR15.Run NR15.Flag.Numerical NR15.Flag.Ordered Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Crossing NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)} {X : Mem Bundle.Packet} {z w : Mem ℕ}


structure Track (d : Mem (Event F)) (c : Bool) (n : ℕ)
    (X : Mem Bundle.Packet) (z w : Mem ℕ) : Prop where
  step : ∀ i < n, Rotor.Law (reel (d i) c) (X i) (X (i+1)) c (z i) (w i)
  up : ∀ i < n, z i ≤ z (i+1)
  old : ∀ i ≤ n, ∀ j ∈ pool (X i) c, j < z i

def limit (X : Mem Bundle.Packet) (c : Bool) (w : Mem ℕ) (o m : ℕ) :=
  #(pool (X o) c) + ∑ i ∈ range m, w (o+i)

def initial (X : Mem Bundle.Packet) (c : Bool) (o : ℕ) (t : ℕ) :=
  if t = 0 then pool (X o) c else ∅

def gate (z : Mem ℕ) (o : ℕ) (t : ℕ) := if t = 0 then 0 else z (o+t)

theorem sliced :
    Pipe.amount m (fun i => w (o+i)) (initial X c o) ≤ limit X c w o m := by
  rw [Pipe.amount,limit,sum_add_distrib]
  apply Nat.add_le_add_right
  by_cases k : m = 0
  · subst m; simp
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.pos_of_ne_zero k))
    (fun i _ l => by simp [initial,l])]
  simp [initial]

variable (a : Track d c n X z w)
include a

theorem Track.rising (h : i ≤ j) (e : j ≤ n) : z i ≤ z j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (a.up _ e)

theorem Track.sound {A : Rotor.Reel F} (u : o+A.1 ≤ n)
    (v : ∀ i < A.1, A.2 i = reel (d (o+i)) c)
    (b : limit X c w o A.1 ≤ r) : Rotor.Sound A r := by
  have y : Rotor.Aligned c A (fun i => X (o+i)) (fun i => X (o+i+1)) (gate z o)
      (fun i => z (o+i)) (fun i => w (o+i)) (initial X c o) := by
    constructor
    · intro i h
      rw [v _ h]
      exact a.step _ (by omega)
    · intro i j h e
      rw [gate,ite_eq_right (by omega)]
      exact a.rising (by omega) (by omega)
    · intro i h
      unfold gate
      split <;> omega
    · intro i h y j b p
      have l : 0 < i := by unfold gate at p;split at p <;> omega
      rw [show o+(i-1)+1 = o+i by omega]
      exact ⟨l,b,rfl⟩
    intro i h y j b p
    have m := a.old (o+i) (by omega) y (mem_pool.mpr ⟨_,b⟩)
    by_cases e : i = 0
    · subst i
      exact mem_pool.mpr ⟨_,b⟩
    rw [gate,ite_eq_right e] at p
    omega
  exact y.sound (sliced.trans b)

end NR15.Flag.Aux.Weave

