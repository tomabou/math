import NR53.ClockRead

/-! Both the clock and the final block scan are charged to the
same program. -/
set_option autoImplicit false
namespace NR53.Front
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] [Field F] in
theorem visit_bound (a : Packet F) : 1 ≤ visitTime a ∧ visitTime a ≤ clockCost a := by
  have v := (aspect_bound _).trans (smaller a)
  exact ⟨v,le_mul_of_one_le_left (zero_le_one.trans v)
      (by rw [rounds_eq]; exact_mod_cast Nat.succ_pos _)⟩

end NR53.Front
