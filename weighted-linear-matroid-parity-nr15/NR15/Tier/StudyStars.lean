import NR15.Tier.StudyTop
import NR15.Flag.OrderedCrownTable
/-! Within-star entries vanish even without a stored dense
coordinate array. Nonempty equality selections are singular. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Top
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root.DNS.Spine (Stars)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Q : H → Tagged F (Fin N) L} {x : Cabinet F}
  {d : H → Ledger F N L}

variable [Fintype H] [DecidableEq H] [Fintype U]
  (valid : Crown.Valid d R x Q)
  (c : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2)
    (Front.piles N x) P Set.univ Q)

abbrev form (D : Skew.Family F (Fin N) U) (x : Cabinet F) :=
  matrixForm (trimmed D x.1.1.1.2).form

include valid c

theorem location (i : Crown.Cells d) (k : Fin N) (t : Crown.coords d R i k ≠ 0) :
    R.ofAxis k = i.1 := by
  rcases i with ⟨u,_|v⟩
  · have a : k = R.hub u := by
      by_contra n
      exact t (show axis F (R.hub u) k = 0 by simp [axis,n])
    exact a ▸ R.own u
  exact (Ledger.inside (c.data.saved.shape c.data.odd) c.labels.1.forgetful
    (valid u).1 v k t).1

variable (stack : Stacked R x P)

include stack
theorem clean (i j : Crown.Cells d) (h : Crown.owner d i = Crown.owner d j) :
    Crown.table d R x i j = 0 := by
  by_contra a
  change (form D x).val (Crown.coords d R i) (Crown.coords d R j) ≠ 0 at a
  obtain ⟨b,r,q⟩ := TF.supports a
  rw [← LinearMap.flip_apply] at q
  obtain ⟨a,t,m⟩ := TF.supports q
  have g : R.ofAxis a = R.ofAxis b :=
    (location valid c i _ t).trans ((congrArg Sigma.fst h).trans (location valid c j _ r).symm)
  rw [LinearMap.flip_apply,form,matrix_at,trim_at,stack.clean _ _ g,ite_self] at m
  exact m rfl

theorem stars (vacuum : ∀ {w b B X Y}, Use Q Set.univ B w b X Y → B ≠ ∅ →
      vac ((form D x).C Y) = 0) :
    Stars (Crown.table d R x) (Crown.owner d) := by
  have child : ∀ i : indices H, Box (Q i.val) (R.hub i.val) (empty d i)
      (moves d i) (groups d i) (order d i) := fun i => (valid i.val).1.pack
  exact (atlas valid c).stars (A:=form D x) (clean valid c stack) (cleared child vacuum)

end NR15.Tier.Study.Top
