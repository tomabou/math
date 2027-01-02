import NR15.Flag.OrderedCrownRead

/-! Retrieve tight contacts even when the physical matrix is
only available on distinct parts and different colours. -/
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

theorem clean (i j : Cells d) (h : owner d i = owner d j) : table d R x i j = 0 := by
  have u := (aligned display i).zone (resident display i)
  have v := (aligned display j).zone (resident display j)
  by_contra a
  change (matrixForm (trimmed D x.1.1.1.2).form).val (coords d R i) (coords d R j) ≠ 0 at a
  obtain ⟨b,r,q⟩ := TF.supports a
  rw [← LinearMap.flip_apply] at q
  obtain ⟨a,t,m⟩ := TF.supports q
  have g : R.ofAxis a = R.ofAxis b :=
    (zone_iff.mp u a t).trans ((congrArg Sigma.fst h).trans (zone_iff.mp v b r).symm)
  rw [LinearMap.flip_apply,matrix_at,trim_at,stack.clean _ _ g,ite_self] at m
  exact m rfl

omit display in
include valid in
theorem mono (i j : Cells d) (h : ink d R tintAt i = ink d R tintAt j) :
    table d R x i j = 0 := by
  by_contra a
  change (matrixForm (trimmed D x.1.1.1.2).form).val (coords d R i) (coords d R j) ≠ 0 at a
  obtain ⟨b,r,q⟩ := TF.supports a
  rw [← LinearMap.flip_apply] at q
  obtain ⟨a,t,m⟩ := TF.supports q
  rw [LinearMap.flip_apply,matrix_at,trim_at] at m
  have g : D.B a b ≠ 0 := fun u => m (by simp [u])
  rw [ink,ink,← hue valid i a t,← hue valid j b r] at h
  unfold Front.paint at h
  rw [stack.root.data.color _ _ g] at h
  split at h <;> simp_all
end NR15.Flag.Ordered.Crown
