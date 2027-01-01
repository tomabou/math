import FastLDMI.Audit.Field.Products
import FastLDMI.MM.Bank

/-!
Polynomial-size witnesses for all frame entries, even for an empty
input. The degree depends only on the chosen constant seed. In
particular no variable exponent such as a logarithm applied to an
input coefficient is needed to build a size.
-/
namespace FastLDMI.Audit.FieldCheck
open MM

variable {a b c q h j : ℕ}

theorem frame_limit (s : Stack a b c h) (v : 2 ≤ q) (e : has s j) :
    j ≤ (q^h)^(a+b+c+1) := by
  induction s with
  | tip =>
    change j = 1 at e
    simp [e]
  | @node h u w x p ih =>
    have localBound (t : ℕ) (ht : t ≤ a+b+c+1) :
        t^(h+1) ≤ (q^(h+1))^(a+b+c+1) := by
      let k := a+b+c+1
      have a₁ : t ≤ q^k :=
        (ht.trans (Nat.le_of_lt Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left v k)
      rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
      exact Nat.pow_le_pow_left a₁ (h+1)
    rcases e with e|e|e|e
    · rw [e,u.correct]
      exact localBound _ (by omega)
    · rw [e,w.correct]
      exact localBound _ (by omega)
    · rw [e,x.correct]
      exact localBound _ (by omega)
    · exact (ih e).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega : q > 0)
        (Nat.le_succ h)) _)

theorem zero_safe (v : 2 ≤ q) (N : ℕ) :
    q^(Dimensions.build a b c q v N).value.height ≤ q*(N+1) := by
  by_cases e : 1 ≤ N
  · exact (Dimensions.build_height v e).2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have h : N = 0 := by omega
  subst N
  rw [Dimensions.build, dif_pos (by omega : 0 < q)]
  simp [Dimensions.base]

theorem stack_limit (s : Seed) (N : ℕ)
    (e : has (Dimensions.build s.a s.b s.c s.base s.base_ge N).value.stack j) :
    j ≤ (s.base*(N+1))^(s.a+s.b+s.c+1) :=
  (frame_limit _ s.base_ge e).trans (Nat.pow_le_pow_left (zero_safe s.base_ge N) _)

end FastLDMI.Audit.FieldCheck
