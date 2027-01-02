import NR15.Flag.OrderedCrownRead

/-! Lower components cannot contribute to a tight source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Crown
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Q : H → Tagged F (Fin N) L} {x : Cabinet F}

variable {d : H → Ledger F N L} {X : ∀ i, Fin (d i).n → Fin N → F}
    (stack : Stacked R x P) (valid : Valid d R x Q)
    (display : ∀ i, Shadow.Shows R (evalAt N x.1.1.1.2) (Front.paint N x.1.1) i (d i) (X i))
local notation "salary" => evalAt N (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "tintAt" => Front.paint N (Prod.fst (Prod.fst x))

include stack display
theorem source (i : Cells d) : trial d R x i =
    if -x.1.1.2.1 = wage d R salary i then D.c ⬝ᵥ shown d R X i else 0 := by
  change eqRow D x.1.1 ⬝ᵥ coords d R i = _
  have u := aligned display i
  split
  next e =>
    rw [dotProduct,dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases a : D.c j = 0
    · simp [eqRow,a]
    by_cases b : shown d R X i j = 0
    · simp [u.exact,b]
    have m := stack.root.base j a
    have t : x.1.1.1.2 j.val ≤ wage d R salary i := u.bound j b
    have p : salary j = wage d R salary i := show x.1.1.1.2 j.val = _ by omega
    rw [eqRow,u.exact,ite_eq_left p,ite_eq_left (show x.1.1.2.1 + x.1.1.1.2 j.val = 0 by omega)]
  next e =>
    apply sum_eq_zero
    intro j _
    by_cases a : coords d R i j = 0
    · simp [a]
    have p : x.1.1.1.2 j.val = wage d R salary i := u.value j a
    rw [eqRow,ite_eq_right (show x.1.1.2.1 + x.1.1.1.2 j.val ≠ 0 by omega),zero_mul]
end NR15.Flag.Ordered.Crown
