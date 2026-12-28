import GMP.Shell.Fill

/-!
# Fixed scalar expressions have a uniform numerical bound

The bound follows by induction on the given syntax derivation.
The procedure's measured cost is unchanged. In particular only the
executed branch contributes to the measured cost.
-/

namespace GMP.Cost

variable {X Y Z F : Type} [Field F] [DecidableEq F]

theorem IndexOp.unit {op : ℕ → ℕ → Run Y} (h : IndexOp op) (a b : ℕ) : (op a b).2 = 1 := by
  cases h <;> rfl

omit [DecidableEq F] in
theorem FieldOp.unit {op : F → F → Run F} (h : FieldOp F op) (a b : F) : (op a b).2 = 1 := by
  cases h <;> rfl

theorem Expr.bounded {f : X → Run Y} (h : Expr F f) : ∃ c : ℕ, ∀ x, (f x).2 ≤ c := by
  induction h with
  | sparseRead => exact ⟨24,fun _ => le_rfl⟩
  | value _ _ => exact ⟨0,fun _ => le_rfl⟩
  | idx op _ _ => exact ⟨1,fun _ => (op.unit _ _).le⟩
  | field op _ _ => exact ⟨1,fun _ => (op.unit _ _).le⟩
  | isZero _ | neg _ | conj _ _ | disj _ _ | read _ _ _ _ | size _ =>
    exact ⟨1,fun _ => le_rfl⟩
  | input _ _ ih =>
    obtain ⟨c,b⟩ := ih
    exact ⟨c, fun _ => b _⟩
  | @bind A B C p q _ _ ha hb =>
    obtain ⟨u,a⟩ := ha
    obtain ⟨v,b⟩ := hb
    exact ⟨u+v+1,fun x => Nat.add_le_add_right (Nat.add_le_add (a x) (b (x,(p x).1))) 1⟩
  | @branch A B p q r _ _ _ ht ha hb =>
    obtain ⟨u,t⟩ := ht
    obtain ⟨v,a⟩ := ha
    obtain ⟨w,b⟩ := hb
    refine ⟨u+max v w+1,?_⟩
    intro x
    unfold Cost.branch
    apply Nat.add_le_add_right
    apply Nat.add_le_add (t x)
    split
    · exact (a x).trans (le_max_left ..)
    exact (b x).trans (le_max_right ..)

end GMP.Cost
