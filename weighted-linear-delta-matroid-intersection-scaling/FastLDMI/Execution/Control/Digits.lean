import FastLDMI.Execution.Control.Division

/-! The alternative divider uses scalar arithmetic, control transfers and comparisons only. The largest possible operand is the larger of the initial divisor and twice the numerator plus one. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

namespace Index

def simple : Event → Bool
  | .load | .store | .literal | .arithmetic | .compare | .branch | .jump => true
  | _ => false

def Simple (l : Sheet) := ∀ z ∈ l, simple z.1 = true

theorem simple_join {l r : Sheet} : Simple (l ++ r) ↔ Simple l ∧ Simple r := by
  simp only [Simple,List.mem_append,or_imp,forall_and]

theorem digit_simple (d q r : ℕ) : Simple (digit d q r).record := by
  unfold digit
  split <;> simp [Simple,simple]

theorem divide_simple (x d : ℕ) : Simple (divide x d).record := by
  induction d using divide.induct x with
  | case1 d h ih =>
    rw [divide,dif_pos h]
    exact simple_join.mpr ⟨simple_join.mpr ⟨by simp [descend,guard,Simple,simple],ih⟩,
      digit_simple _ _ _⟩
  | case2 d h =>
    rw [divide,dif_neg h]
    simp [stop,guard,Simple,simple]

theorem digit_within {d q r : ℕ} (p : 2*x+1 ≤ b) (a : d ≤ x) (u : q ≤ x) (v : r ≤ x) :
    Within b (digit d q r).record := by
  unfold digit
  split <;> simp [Within] <;> omega

theorem divide_within (x d : ℕ) (p : 2*x+1 ≤ b) (a : d ≤ b) :
    Within b (divide x d).record := by
  induction d using divide.induct x with
  | case1 d h ih =>
    rw [divide,dif_pos h]
    simp only [combine,within_join,divide_value]
    exact ⟨⟨by simp [descend,guard,Within];omega,ih (by omega)⟩,
      digit_within p h.2 (Nat.div_le_self ..) (Nat.mod_le ..)⟩
  | case2 d h =>
    rw [divide,dif_neg h]
    simp [stop,guard,Within];omega

theorem divide_fits (x d : ℕ) :
    Within (max d (2*x+1)) (divide x d).record :=
  divide_within x d (le_max_right ..) (le_max_left ..)

end Index

end FastLDMI.Steps.Arithmetic
