import NR15.Flag.OrderedCrownRead

/-! Trimming and source masking are scalar tests after evaluation. -/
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
theorem value (i j : Cells d) : table d R x i j =
    if wage d R salary i + wage d R salary j = 0 then
      (matrixForm D.form).val (shown d R X i) (shown d R X j) else 0 := by
  change (matrixForm (trimmed D x.1.1.1.2).form).val (coords d R i) (coords d R j) = _
  have p := (aligned display i).value
  have q := (aligned display j).value
  split
  next e =>
    rw [← Shadow.matched (legal stack) (aligned display i) (aligned display j) e,
      ← Hubs.columns (coords d R i),← Hubs.columns (coords d R j)]
    simp only [map_sum,LinearMap.sum_apply]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    by_cases t : coords d R i a = 0
    · simp [t]
    by_cases r : coords d R j b = 0
    · simp [r]
    have z : x.1.1.1.2 a.val + x.1.1.1.2 b.val = 0 := by
      exact (congrArg₂ (· + ·) (p a t) (q b r)).trans e
    simp [matrix_at,trim_at,z]
  next e =>
    by_contra c
    obtain ⟨b,r,g⟩ := TF.supports c
    rw [← LinearMap.flip_apply] at g
    obtain ⟨a,t,m⟩ := TF.supports g
    rw [LinearMap.flip_apply,matrix_at,trim_at] at m
    exact e ((congrArg₂ (· + ·) (p a t) (q b r)).symm.trans
      (by_contradiction fun h => m (ite_eq_right h)))

end NR15.Flag.Ordered.Crown
