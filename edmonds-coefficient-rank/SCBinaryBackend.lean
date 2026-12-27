import SCBinaryCost

/-!
# A bit-level backend for the rational algorithm

Each scalar primitive is certified in the restricted Boolean fragment.
The surrounding program may still use the original index operations.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Binary

local instance : Height (ZMod 2) := trivialHeight (ZMod 2)

def backend (H : ℕ) : Backend ℚ (ZMod 2) (Fraction H) := by
  refine {
    cap := H
    scale := simCost H
    positive := simCost_pos H
    peak := 0
    repr := Rep
    zero := (constant H (encode H 0)).code
    one := (constant H (encode H 1)).code
    unary := fun op => (unary H op).code
    binary := fun op => (binary H op).code
    test := (isZero H).code
    gauge := .blank
    zero_safe := (constant H (encode H 0)).safe _
    one_safe := (constant H (encode H 1)).safe _
    unary_safe := fun op => (unary H op).safe _
    binary_safe := fun op => (binary H op).safe _
    test_safe := (isZero H).safe _
    zero_work := (constant H (encode H 0)).work_le
    one_work := (constant H (encode H 1)).work_le
    unary_work := fun op => (unary H op).work_le
    binary_work := fun op => (binary H op).work_le
    test_work := (isZero H).work_le
    zero_ok := (constant H (encode H 0)).good (rep_encode (by simp))
    one_ok := (constant H (encode H 1)).good (rep_encode (by simp))
    unary_ok := ?_
    binary_ok := ?_
    test_ok := ?_
  }
  · intro op x p hp _
    apply (unary H op).good
    cases op
    · exact rep_neg hp
    · exact rep_inv hp
  · intro op x y p q hp hq hx hy _
    apply (binary H op).good
    cases op
    · exact rep_add hp hq hx hy
    · exact rep_sub hp hq hx hy
    · exact rep_mul hp hq hx hy
    · exact rep_div hp hq hx hy
  · intro x p hp _
    apply (isZero H).good
    rw [Bool.eq_iff_iff,@decide_eq_true_eq (x = 0) (Classical.propDecidable _)]
    exact (rep_isZero hp).symm

/-- The primitive programs in this backend use only gates and handle operations. -/
theorem backend_gates (H : ℕ) :
    Gates (backend H).zero ∧ Gates (backend H).one ∧
    (∀ op, Gates ((backend H).unary op)) ∧
    (∀ op, Gates ((backend H).binary op)) ∧ Gates (backend H).test :=
  ⟨(constant H (encode H 0)).gates,(constant H (encode H 1)).gates,
    fun op => (unary H op).gates,fun op => (binary H op).gates,(isZero H).gates⟩

theorem Gates.noField {X Y : Type} {p : Code (ZMod 2) X Y} (h : Gates p) :
    p.NoField := by
  induction h <;> simp_all [Code.NoField]

theorem backend_noField (H : ℕ) : (backend H).NoField := by
  obtain ⟨z,o,u,b,t⟩ := backend_gates H
  exact ⟨z.noField,o.noField,fun op => (u op).noField,fun op => (b op).noField,t.noField⟩

end BoundedRank.Binary
