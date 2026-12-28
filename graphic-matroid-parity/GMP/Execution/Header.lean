import GMP.Execution.Code

/-!
# Implementing the sparse reservation with index instructions

Run this code on the first free address and the requested capacity.
It returns the new first free address and the three indices of the
owned descriptor. No contents of the reserved range are inspected.
-/

namespace GMP.Execution.Table

open GMP.Cost ScalarTrace

abbrev Descriptor := ℕ × ℕ × ℕ

def descriptor (F : Type) : Format F false Descriptor :=
  .pair .index (.pair .index .index)

/-- Compute the span, save the base, advance the frontier and clear
the count. The requested capacity transfers to the descriptor. -/
def header (F : Type) : Code F (ℕ × ℕ) (ℕ × Descriptor) :=
  .observe <|
  .bind (.idx .mul (.lit .index 3) (.snd .arg)) <|
  .bind (.value .index (.fst (.fst .arg))) <|
  .bind (.idx .add (.snd .arg) (.snd (.fst .arg))) <|
  .bind (.value .index (.lit .index 0)) <|
  .value (.pair .index (descriptor F))
    (.pair (.snd (.fst .arg)) (.pair (.snd (.fst (.fst .arg)))
      (.pair (.snd (.fst (.fst (.fst (.fst .arg))))) (.snd .arg))))

variable (F : Type) [Field F] [DecidableEq F]

theorem header_eval (base n : ℕ) :
    (header F).eval (base,n) = ((base + 3*n,base,n,0),(make n).2) := rfl

theorem header_cost (base n : ℕ) :
    ((header F).eval (base,n)).2.length = 6 := rfl

/-- Even a zero capacity uses the same header instructions. For each
in-range index all three addresses lie below the new frontier and are
at least the old frontier. Initial contents are arbitrary. -/
theorem reservation (base n : ℕ) (a : Array ℕ) (ha : a.size = 3*n) :
    let u := (header F).eval (base,n)
    u.2 = ((Code.reserve (F := F)).eval n).2 ∧
      u.1.1 = base + a.size ∧ u.1.2.1 = base ∧
      Sparse.Models ((Code.reserve (F := F)).eval n).1 (u.1.2.2.1,u.1.2.2.2,a) ∧
      ∀ i < n, ∀ j < 3, base ≤ u.1.2.1 + 3*i + j ∧ u.1.2.1 + 3*i + j < u.1.1 := by
  rw [header_eval]
  refine ⟨rfl,by rw [ha],rfl,realizes_make n a ha,?_⟩
  intro i hi j hj
  change base ≤ base + 3*i + j ∧ base + 3*i + j < base + 3*n
  omega

end GMP.Execution.Table
