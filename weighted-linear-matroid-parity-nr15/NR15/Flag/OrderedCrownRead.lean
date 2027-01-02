import NR15.Flag.OrderedCrown

/-! The leading-price term of each physical display gives the
ranked candidate for the trial, including at hub positions. -/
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

include stack in
theorem legal : Wedge.Legal salary tintAt (matrixForm D.form) := by
  intro i j g
  rw [matrix_at] at g
  refine ⟨stack.root.pair _ _ g,?_⟩
  have k := stack.root.data.color i j g
  unfold Front.paint
  rw [k]
  split <;> simp_all

include valid in
theorem hue (i : Cells d) : solid tintAt (tone d R tintAt i) (coords d R i) := by
  rcases i with ⟨u,_|v⟩
  · change solid tintAt (tintAt (R.hub u)) (axis F (R.hub u))
    intro j g
    exact congrArg _ (by_contradiction fun h => g (by simp [axis,h]))
  exact (valid u).1.hues v

include display
theorem resident (i : Cells d) : shown d R X i ∈ zone F (grove R i.1) := by
  rcases i with ⟨u,_|v⟩
  · exact atom (R.own u)
  exact (display u).here v

theorem aligned (i : Cells d) :
    Shadow.Below salary (wage d R salary i) (shown d R X i) (coords d R i) := by
  rcases i with ⟨u,_|v⟩
  · apply Shadow.Below.same
    change solid salary (salary (R.hub u)) (axis F (R.hub u))
    intro j g
    exact congrArg _ (by_contradiction fun h => g (by simp [axis,h]))
  exact (display u).aligned v
end NR15.Flag.Ordered.Crown
