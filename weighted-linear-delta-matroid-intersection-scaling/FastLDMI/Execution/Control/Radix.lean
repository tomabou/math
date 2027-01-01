import FastLDMI.Execution.Control.Refine
import FastLDMI.MM.Stack

/-! The frame height is variable. A radix is fixed by the matrix program, so the largest iterated length is bounded by a fixed-degree polynomial including for zero input size. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

namespace Index

theorem splitRadix {h : ℕ} (i : Fin (a^(h+1))) :
    Refines i.val a (MM.high i).val (MM.low i).val (a^(h+1)) ∧
    0 < a ∧ a*(MM.high i).val + (MM.low i).val = i.val := by
  have w := (MM.low i).isLt
  exact ⟨refines i.isLt.le (Nat.le_self_pow (by omega) _),by omega,Nat.div_add_mod ..⟩

theorem height_base {c q : ℕ} (h : 2 ≤ q) (a b n : ℕ) :
    let u := (Dimensions.build a b c q h n).value.height
    q^u ≤ q*(n+1) := by
  by_cases hn : 1 ≤ n
  · exact (Dimensions.build_height (a:=a) (b:=b) (c:=c) h hn).2.trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _))
  dsimp only
  rw [show n = 0 by omega,Dimensions.build,dif_pos (by omega)]
  simp only [Dimensions.push_height,Dimensions.base,Nat.zero_add,pow_one,Nat.mul_one,le_refl]

theorem frame_power {c q : ℕ} (h : 2 ≤ q) (a b n d : ℕ) :
    let u := (Dimensions.build a b c q h n).value.height
    ∀ j ≤ u, d^j ≤ (q*(n+1))^d := by
  intro u j k
  calc
    d^j ≤ (q^d)^j := Nat.pow_le_pow_left
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h d)) _
    _ = (q^j)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (q*(n+1))^d := Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right (by omega) k).trans (height_base h a b n)) _

theorem descent (q n : ℕ) (m : x ≤ n) (u : q ≤ x) (h : 2 ≤ q) :
    Refines x q (x/q) (x%q) n ∧ x/q < x :=
  ⟨refines m (u.trans m),Nat.div_lt_self (by omega) h⟩

end Index

end FastLDMI.Steps.Arithmetic
