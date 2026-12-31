import NR53.DelayFlow

/-! The read surcharge is monotone through the entire execution. Metering counts the actual reads of a core program, without changing values or branches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

theorem Flow.steps_mono {g : ℕ → (X × ℕ) × S → Episode S}
    (h : ∀ q x, q ≤ (g q x).extra) (q : ℕ) (x : X) (s : S) (n : ℕ) :
    q ≤ (steps g q x s n).extra := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (h _ _)

theorem Flow.reserve (p : Flow F X Y) (q : ℕ) (x : X) : q ≤ (p.run q x).extra := by
  induction p generalizing q with
  | core | inside => exact le_rfl
  | install => exact le_max_left _ _
  | seq _ _ a b => exact (a q x).trans (b _ _)
  | pair _ _ a b => exact (a q x).trans (b _ _)
  | loop _ h => exact steps_mono h _ _ _ _
  | branch _ _ _ t a b =>
    simp only [run]
    split <;> first | exact (t q x).trans (a _ x) | exact (t q x).trans (b _ x)

theorem Flow.core_trace (p : Code F X Y) (x : X) :
    ∃ reads, reads ≤ (p.run x).2 ∧ ∀ q,
      (Flow.core p).run q x = ⟨(p.run x).1,(p.run x).2+reads*q,q,True⟩ := by
  obtain ⟨r,h,l⟩ := Scope.reads p x
  exact ⟨r,h,fun q => by rw [Flow.run,l]⟩

theorem Scope.cost_bound (p : Code F X Y) (x : X) {k : ℕ} (h : 1 ≤ k) :
    (p.metered k x).1 = (p.run x).1 ∧ (p.metered k x).2 ≤ (p.run x).2*k := by
  obtain ⟨r,b,u⟩ := Scope.reads p x
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,u,mul_add,mul_one]
  exact ⟨rfl,Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _⟩

theorem Scope.Seal.bill_le (s : Scope.Seal F Y) (n : ℕ) {k : ℕ} (h : 1 ≤ k) :
    s.bill k n ≤ s.charge n*k := by
  obtain ⟨r,b,u⟩ := s.exact n
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,u,mul_add,mul_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _

end NR53
