import FastLDMI.Execution.Control.Digits

/-! A common certificate for using the optional divider at an address computation. The reference length controls both the arithmetic budget and the sizes of individual operands. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

namespace Index

structure Refines (x d q r N : ℕ) : Prop where
  exactValue : (divide x d).value = (q,r)
  noDiv : Simple (divide x d).record
  budget : (divide x d).record.length ≤ 8+20*(N.log2+1)
  small : Within (2*N+1) (divide x d).record

theorem refines (a : x ≤ N) (c : d ≤ N) : Refines x d (x/d) (x%d) N := by
  have e : x.log2 ≤ N.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right a
  exact ⟨divide_value x d,divide_simple x d,(divide_cost x d).trans (by omega),
    divide_within x d (by omega) (by omega)⟩

theorem half (a : x ≤ N) : Refines x 2 (x/2) (x%2) (N+2) :=
  refines (by omega) (by omega)

theorem planDivisor (a : x ≤ N) : Refines x 16 (x/16) (x%16) (N+16) :=
  refines (by omega) (by omega)

end Index

end FastLDMI.Steps.Arithmetic
