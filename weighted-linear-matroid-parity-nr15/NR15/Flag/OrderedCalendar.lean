import NR15.Flag.OrderedClerk

/-! An actual history of all live parts. Repeated mass reduction at
positive depth is only used to name the labels for the proof. A
dormant part incurs no solver call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {u n : ℕ} {a b : ℤ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

inductive Calendar (A : Matrix (Fin N) (Fin N) F) (τ : Reprice.Task K N)
    (f : L → K) (pay : L → ℤ) (s : Fin N → ℤ) :
    {U H : Type} → {D : Skew.Family F (Fin N) U} → (R : Hubs D H) →
    (p : Fin N → ℤ) → (h : Fin N → Pile F) → (P : H → FamilyOut F (Fin N)) →
    (T : Set H) → (Q : H → Tagged F (Fin N) L) → Prop
  | leaf {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
      {p : Fin N → ℤ} {h : Fin N → Pile F} {P : H → FamilyOut F (Fin N)}
      {T : Set H} (a : Data A τ f pay R p s h P T)
      (b : ∀ i, (h i).2.1 = 0) :
      Calendar A τ f pay s R p h P T (leafTags R τ f p s)
  | panel {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
      {p : Fin N → ℤ} {h : Fin N → Pile F} {P : H → FamilyOut F (Fin N)}
      {T : Set H} (a : Data A τ f pay R p s h P T)
      (e : ∃ i, (h i).2.1 ≠ 0) (z : Layer R p s h P)
      {q : z.Tops → Tagged F (Fin N) L}
      (c : Calendar A τ f pay s z.hubs (Drain.before R p h)
        z.pile z.parts (z.boss ⁻¹' T) q) :
      Calendar A τ f pay s R p h P T (Recover.restore z.split q z.boss P)

theorem calendar (a : Data A τ f pay R p s h P T) :
    ∃ Q, Calendar A τ f pay s R p h P T Q := by
  generalize y : mass h = n
  induction n using Nat.strong_induction_on generalizing U H p h with
  | h n ih =>
  by_cases b : ∀ i, (h i).2.1 = 0
  · exact ⟨_,.leaf a b⟩
  obtain ⟨z⟩ := layer a.saved a.odd
  obtain ⟨q,t⟩ := ih _ ((decrease z a.saved a.depth (not_forall.mp b)).trans_eq y)
    (a.lower z) rfl
  exact ⟨_,.panel a (not_forall.mp b) z t⟩

namespace Calendar
variable (c : Calendar A τ f pay s R p h P T Q)
include c

theorem data : Data A τ f pay R p s h P T := by
  cases c with
  | leaf a => exact a
  | panel a => exact a

theorem labels [hu : Fintype U] :
    Exact A τ f pay R h P T Q ∧ Determined Q T := by
  revert hu
  induction c with
  | leaf a t => intro hu; exact ⟨flat a t,deterministic (a.initial t)⟩
  | panel a _ z _ ih =>
    intro hu
    obtain ⟨t,b⟩ := ih
    exact ⟨Root.Tags.lift a z t,determined_lift z t b⟩

theorem sound [Fintype U] (u : Safe Q T) : Sound Q T R.hub := by
  obtain ⟨t,d⟩ := c.labels
  exact Tier.Tree.sound (c.data.saved.shape c.data.odd) d t.forgetful t.account u

end Calendar
end NR15.Flag.Ordered
