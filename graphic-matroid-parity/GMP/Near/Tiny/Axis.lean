import GMP.Near.Tiny.Shape

/-!
# The cell containing a short-list occurrence

On one axis, take any slot with maximal compressed lower bound
below or at the local position. A distinguished slot at zero
is always available. No ordering or distinctness of cuts is needed.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def slot (d : Shape) (v t j : ℕ) :=
  if j = 0 then 0 else field (radix d) v ((j-1)*4+t)

def improve (r j b : ℕ) (a : ℕ × ℕ) :=
  if decide (b ≤ r) && decide (a.1 ≤ b) then (b,j+1) else a

def peak (d : Shape) (v t r : ℕ) :=
  sweep (fun j a => improve r j (slot d v t (j+1)) a) (0,0) d.2

def choose (d : Shape) (v t r : ℕ) := (peak d v t r).2

structure Covers (d : Shape) (v t r j : ℕ) : Prop where
  valid : j < unitSize d
  here : slot d v t j ≤ r
  maximal : ∀ l < unitSize d, slot d v t l ≤ r → slot d v t l ≤ slot d v t j

theorem choose_spec (d : Shape) (v t r : ℕ) : Covers d v t r (choose d v t r) := by
  let H := fun i (a : ℕ × ℕ) => a.2 ≤ i ∧ slot d v t a.2 = a.1 ∧ a.1 ≤ r ∧
    ∀ l ≤ i, slot d v t l ≤ r → slot d v t l ≤ a.1
  have start : H 0 (0,0) := by
    simp [H, slot]
  have step (j : ℕ) (_ : j < d.2) (a) (h : H j a) :
      H (j+1) (improve r j (slot d v t (j+1)) a) := by
    unfold improve
    split
    next ok =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      refine ⟨le_rfl,rfl,ok.1,?_⟩
      intro l hl hle
      rcases Nat.eq_or_lt_of_le hl with eq|lt
      · subst l; exact le_rfl
      exact (h.2.2.2 l (Nat.le_of_lt_succ lt) hle).trans ok.2
    next bad =>
      refine ⟨Nat.le_succ_of_le h.1,h.2.1,h.2.2.1,?_⟩
      intro l hl hle
      rcases Nat.eq_or_lt_of_le hl with eq|lt
      · subst l
        simp [hle] at bad
        exact bad.le
      exact h.2.2.2 l (Nat.le_of_lt_succ lt) hle
  have h : H d.2 (peak d v t r) := sweep_spec H start step
  unfold choose
  refine ⟨Nat.lt_succ_of_le h.1,h.2.1.trans_le h.2.2.1,?_⟩
  intro l hl hle
  exact (h.2.2.2 l (Nat.le_of_lt_succ hl) hle).trans_eq h.2.1.symm

end GMP.Near.Tiny
