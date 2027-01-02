import NR15.Flag.GateVisible

/-! The vacuum hypotheses of the flag comparison are consequences of
a genuine branch, its child books and one off-pivot heavy coordinate. -/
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
  {heavy : z.Tops}

private theorem diag {i j : Fin N} (u : i ≠ j) :
    coord F i (axis F j) = 0 := by simp [coord,axis,u]

theorem mounted
    [DecidableEq C] [Fintype C]
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
    (cut : Heavy.Split o heavy small large)
    (inside : z.boss heavy = k) (a : z.hubs.ofAxis i = heavy)
    (b : i ≠ R.hub k) (c : i ≠ z.hubs.hub heavy) :
    (direct (o ∘ small) z.hubs.hub (v ∘ small) (trial z k)
      (z.hubs.hub heavy) (v ∘ large)).NeutralFree (contact z) := by
  have sub : {i | z.boss i = k} ⊆ z.boss ⁻¹' T := by
    intro j e
    change z.boss j ∈ T
    exact (show z.boss j = k from e).symm ▸ m
  have eq : R.ofAxis i = k := (z.belongs _).symm.trans ((congrArg z.boss a).trans inside)
  have ne (j : S) : z.hubs.ofAxis i ≠ o (small j) := by
    rw [a]; exact Ne.symm (cut.small j)

  have light : Heavy.cleared (contact z) o z.hubs.hub v :=
    g.cleared (step saved odd forgetful snd m) (vacuum z k)
  have e₁ (j : S) : coord F i (axis F (z.hubs.hub (o (small j)))) = 0 :=
    diag fun u => ne j ((congrArg z.hubs.ofAxis u).trans (z.hubs.own _))
  have e₂ (j : S) : coord F i (v (small j)) = 0 :=
    childAt odd forgetful g _ (ne j)
  have e₃ := attainable saved odd forgetful snd m old g eq b
  exact neutral (start:=trial z k) cut light (coord F i) (diag c) e₁ e₂ e₃

end NR15.Flag.Pf.Tag.Setting
