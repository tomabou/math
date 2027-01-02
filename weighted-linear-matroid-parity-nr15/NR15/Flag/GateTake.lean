import NR15.Flag.GateChain

/-! Retire a live parent reading through one actual stored layer.
The child witness has precisely the restriction of the parent label
to the marked heavy child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L] [Fintype L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {pay : L → ℤ} {own : z.Tops → Set L}


variable {S J : Type} [Fintype S] {small : S → C} {large : J → C}
  {heavy : z.Tops} {hit : Prop} {width : ℕ}
  {B : Finset L} {Y : Channel F (Fin N)}

theorem take
    [DecidableEq C] [Fintype C]
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (acct : Recover.Account q (z.boss ⁻¹' T) pay own)
    (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
    (cut : Heavy.Split o heavy small large)
    (inside : z.boss heavy = k) (a : z.hubs.ofAxis i = heavy)
    (b : i ≠ R.hub k) (c : i ≠ z.hubs.hub heavy)
    (marked : markedOn own B heavy)
    (pos : Position (o ∘ small) z.hubs.hub (v ∘ small) (trial z k)
      (z.hubs.hub heavy) (v ∘ large) (contact z))
    (enc : hit → Nonempty (pos.Enclosed width))
    (x : Leg (Recover.restore z.split q z.boss P) R.hub k B) :
    ∃ y : Leg q z.hubs.hub heavy (partID own B heavy),
      Limited width (marks {j | z.boss j = k} own B heavy).card hit
        (Leg.earlier pos.input y)
        (Leg.earlier (pos.initial.map z.L₀) x) := by
  obtain ⟨U,e,n,l⟩ :=
    physical saved odd forgetful snd m old acct g cut inside a b c x.valid
      x.alive marked pos enc
  exact ⟨⟨U,e,n⟩,l⟩

end NR15.Flag.Pf.Tag.Setting
