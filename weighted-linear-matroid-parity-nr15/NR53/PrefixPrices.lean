import NR53.PrefixCell
import NR53.OriginalPrice

/-! The cached length and the amount spent as pivot recover every signed price change independently of the stack height. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pile
open Finset
variable {F : Type} [Field F] {n q i j a : ℕ} {h k : Pile F}

open NR53.Phys

def total (h : Pile F) := h.1 + (prefixAt h h.2.1).1
def factor (h : Pile F) := (prefixAt h h.2.1).2.2

def cash (h : Pile F) (i j : ℕ) (p : ℤ) :=
  let u := prefixAt h h.2.1
  p + adjust i j h.1 + ((u.1:ℤ) - 2*u.2.1)

theorem Sums.buried {i : Fin n} (t : Sums i.val h) :
    (prefixAt h h.2.1).1 - (2:ℤ)*(prefixAt h h.2.1).2.1 = Phys.buried i h := by
  suffices ∀ q, q ≤ h.2.1 → (prefixAt h q).1 - (2:ℤ)*(prefixAt h q).2.1 =
      ∑ k ∈ range q, adjust i.val (h.2.2 k).2.1 (h.2.2 k).1 from this _ le_rfl
  intro q m
  induction q with
  | zero => simp [prefix_zero]
  | succ q ih =>
    rw [sum_range_succ,← ih (by omega),t q m]
    simp only [adjust]
    split <;> omega

theorem Sums.cash_eq {i : Fin n} (t : Sums i.val h) (j : Fin n) (p : ℤ) :
    cash h i.val j.val p = originalPrice i j p h := by
  simp only [cash,originalPrice,t.buried]

theorem Sums.head (t : Sums i h) (m : 0 < h.2.1) :
    prefixAt h h.2.1 =
      let u := prefixAt (Pile.pop h) (Pile.pop h).2.1
      let v := top h
      (u.1+v.1,u.2.1+(if i = v.2.1 then v.1 else 0),u.2.2+v.2.2.1) := by
  have w := t (h.2.1-1) (Nat.sub_lt m (by decide))
  rw [Nat.sub_add_cancel m] at w
  exact w

theorem Sums.total_pop (t : Sums i h) (m : 0 < h.2.1) : total h = h.1 + total (Pile.pop h) := by
  simp only [total,t.head m,Pile.pop,Nat.add_comm (top h).1]

theorem Sums.factor_pop (t : Sums i h) (m : 0 < h.2.1) :
    factor h = factor (Pile.pop h) + (top h).2.2.1 := by simp only [factor,t.head m]

theorem Same.factor_eq (r : Same h k) : factor h = factor k := by
  rw [factor,factor,r.prefix le_rfl,r.height]

end NR53.Front.Pile
