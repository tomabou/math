import NR15.Flag.OrderedHue

/-! The grading hypotheses for the actual branch contact and trial
come from the saved legal prices. -/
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
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {labels : C → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}

theorem contact_compatible (z : Layer R p s h P) : Compatible 0 s (contact z) (contact z) := by
  have q : Compatible (Drain.before R p h) s (matrixForm z.K_alt) (contact z) :=
    z.K_legal.zero_slack
  intro i
  refine ⟨?_,fun _ => by simp⟩
  intro j e
  rw [(q i).tight] at e
  split at e
  · exact ⟨by simp,((q i).lower _ e).2⟩
  exact (e rfl).elim

theorem trial_priced (z : Layer R p s h P) (k : H) :
    Wedge.Priced 0 s 0 (-s (R.hub k)) (trial z k) (trial z k) := by
  refine ⟨?_,fun _ => by simp⟩
  intro i e
  rw [trial_axis] at e
  split at e
  next t => subst i; simp
  split at e
  next t =>
    have g := (z.shear.same i e).2
    rw [Wedge.home,t.1] at g
    simp [g]
  exact (e rfl).elim

theorem shear_solid (z : Layer R p s h P) (i : Fin N) :
    solid s (s i) (z.L₀ (axis F i)) := by
  intro j e
  have h := ((z.shear.priced i).tight_weight.cut_pair (priced_coord 0 s j))
  apply neg_add_eq_zero.mp
  apply (h.read_zero ?_).2
  rw [← eval_first]
  change firstVec (gen F (z.L₀ (axis F i))) j ≠ 0
  rw [first_atom]
  exact e

theorem placed [Fintype C] (k : H)
    (a : ∀ i, mono s (v i)) (t : Choice o) :
    mono s (family (meld z k) (R.hub k) o (letter o z.hubs.hub v) t) := by
  rw [family_eq,Function.comp_apply]
  obtain ⟨w,u⟩ := grade (stem:=z.hubs.hub) a t
    (trial_priced z k) (contact_compatible z)
  exact ⟨w,u.through (shear_solid z)⟩

end NR15.Flag.Ordered
