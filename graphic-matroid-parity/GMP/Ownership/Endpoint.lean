import GMP.Ownership.Program
import GMP.Execution.Physical

/-! # The input type and execution relation of the graphic solver -/

namespace GMP.Execution.Ownership

open Bundle

variable {F : Type} [Field F] [DecidableEq F]

/-- The sole input buffer has name zero. All its cells are indices. -/
def initial : Bank := ⟨.pair .empty (.header 0 .empty),1⟩

theorem initial_unique : initial.Unique := by
  intro i
  cases i <;> simp [initial,count,issued]

/-- No validity hypothesis is needed. The returned log is the physical
execution and every name occurs at most once in the annotation. -/
theorem endpoints (p : Code F (ℕ × Array ℕ) (Array Bool)) (n : ℕ) (a : Array ℕ) :
    let z := run p (n,a) initial
    p.Executes (n,a) z.result ∧ z.bank.next ≤ 1 + z.result.2.length ∧
    ∀ i, count i z.bank.owners ≤ 1 ∧ (z.bank.next ≤ i → count i z.bank.owners = 0) := by
  obtain ⟨e,h,_,_,b⟩ := unique p (n,a) initial initial_unique
  refine ⟨(p.executes_iff _ _).mpr e.symm,b,fun i => ?_⟩
  have t := h i
  unfold issued at t
  split at t <;> omega

end GMP.Execution.Ownership
