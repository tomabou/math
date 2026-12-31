import NR53.InitLabReadInstall
import NR53.InitLabReadInside

/-! Follow the exact subprograms and reserves that the execution visits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
variable {F X Y Z R : Type} [Field F] [DecidableEq F] {q b : ℕ}

open ReadAudit

/-- Check all executed blocks at the actual reserve on entry to each block.
For a loop, the reserve and state are taken from the corresponding prefix. -/
def Audited : {A B : Type} → Flow F A B → ℕ → A → Prop
  | _,_,.core p,q,x =>
    ∃ n, n ≤ (p.run x).2 ∧
      (Flow.core p).run q x = ⟨(p.run x).1,(p.run x).2+n*q,q,True⟩
  | _,_,.seq p u,q,x =>
    p.Audited q x ∧ u.Audited (p.run q x).extra (p.run q x).val
  | _,_,.pair p u,q,x =>
    p.Audited q x ∧ u.Audited (p.run q x).extra x
  | _,_,.branch t p u,q,x =>
    let s := t.run q x
    t.Audited q x ∧ if s.val then p.Audited s.extra x else u.Audited s.extra x
  | _,_,.loop p,q,x =>
    ∀ i < x.1.2, let s := steps p.run q x.1.1 x.2 i
    p.Audited s.extra ((x.1.1,i),s.val)
  | _,_,.install s g,q,x => Installed s g q x
  | _,_,.inside g s p,q,x => Local g s p q x

variable {S : Type}
theorem step_valid (p : Flow F ((X × ℕ) × S) S) (x : X) (s : S) (n i : ℕ)
    (h : (steps p.run q x s n).valid) (hi : i < n) :
    let a := steps p.run q x s i
    (p.run a.extra ((x,i),a.val)).valid := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl
    · exact ih h.1 a
    exact h.2

end NR53.Flow
