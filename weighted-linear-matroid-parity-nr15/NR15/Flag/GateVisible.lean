import NR15.Flag.GateField

/-! Select a visible coefficient from the actual parity closure. -/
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


theorem attainable
    [DecidableEq C] [Fintype C]
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
    (a : R.ofAxis i = k) (b : i ≠ R.hub k) :
    ∃ u : Choice o,
      responseOn (contact z) (trial z k) (letter o z.hubs.hub v) u i ≠ 0 := by
  have sub : {i | z.boss i = k} ⊆ z.boss ⁻¹' T := by
    intro j e
    change z.boss j ∈ T
    exact (show z.boss j = k from e).symm ▸ m
  obtain ⟨w,d,x,y,t,n⟩ := testStar (i:=i) (realizes (saved.shape odd) k) a b
  have eq : (fun i => forget (Recover.restore z.split q z.boss P i)) = P := by
    apply forget_restore
    rw [forgetful]
    exact z.backed
  have tag : forget (Recover.restore z.split q z.boss P k) w d x y := by
    rw [show forget (Recover.restore z.split q z.boss P k) = P k from congrFun eq k]
    exact t
  obtain ⟨J,l⟩ := tag

  let u := responseOn (o:=o) (contact z) (trial z k) (letter o z.hubs.hub v)
  have r := (step saved odd forgetful snd m).covered (g.cover old sub) l
  rw [family_eq] at r
  by_contra! e
  have f : Tier.above F (z.L₀ ∘ u) (amount (fun _ : C => (Fintype.card L : ℤ))) (J.card:ℤ) ≤
      LinearMap.ker (coord F i) := by
    refine Tier.above_le fun c _ => ?_
    change z.L₀ (u c) i = 0
    rw [shearOut z _ a b]
    exact e c
  exact n (f r)

end NR15.Flag.Pf.Tag.Setting
