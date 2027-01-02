import NR15.Flag.OrderedRegular
import NR15.Flag.GateMounted

/-! Physical certificate for a heavy child. The nondegeneracy
condition asks only for one leg different from the parent stem. -/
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

open Pf.Tag.Setting Submodule
variable {S J : Type} {small : S → C} {large : J → C} {heavy : z.Tops}
  (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
  (cut : Heavy.Split o heavy small large)

include odd forgetful g cut in
theorem certify [Fintype C] [Fintype S] [Fintype L]
    (saved : Loaded R s p h P)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (e : z.boss heavy = k) (t : ∀ i, mono s (v i))
    (r : LinearIndependent F (v ∘ large))
    (a : i ∈ stems z heavy) (b : i ≠ R.hub k) :
    ∃ (l : Legs (contact z) (trial z k) (z.hubs.hub heavy) (o ∘ small)
      z.hubs.hub (v ∘ small) (v ∘ large)) (paint : J → ℤ),
      Certified l s (grove R k) (stems z heavy) paint := by
  have h := segment odd forgetful g cut e t r
  obtain ⟨l,p⟩ := h.colorable (trial_priced z k) (contact_compatible z)
  choose paint grad using h.colors
  exact ⟨l,paint,h,loaded odd forgetful g cut e,grad,
    mounted saved odd forgetful snd m old g cut e a.1 b a.2,p⟩

end NR15.Flag.Ordered
