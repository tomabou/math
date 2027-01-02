import NR15.Flag.GateClear

/-! A column saved by one child cannot occupy a physical leg of
a different child. The parent shear leaves every non-stem leg fixed. -/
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


theorem childAt
    (odd : ∀ j, s j % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
    (a : C) (e : z.hubs.ofAxis i ≠ o a) :
    v a i = 0 := by
  have n : i ≠ z.hubs.hub (o a) := by
    rintro rfl
    exact e (z.hubs.own _)
  have t : Submodule.span F (body q (o a)) ≤
      LinearMap.ker ((coord F i).comp (response (coord F (z.hubs.hub (o a))))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,_,_,_,_,m⟩
    exact outsideStar (i:=i) (realizes (z.loaded.shape odd) (o a)) e n
      (Real forgetful m)
  have r := t (g.original a)
  change response (coord F _) (spoke F _ (v a)) i = 0 at r
  rwa [spoke_read _ _ (g.free a)] at r

theorem shearOut
    (z : Layer R p s h P) (x : Fin N → F)
    (a : R.ofAxis i = k) (b : i ≠ R.hub k) : z.L₀ x i = x i := by
  have m (j : Fin N) : i ≠ Wedge.home R j := by
    intro e
    have u : R.ofAxis j = k := (R.own _).symm.trans
      ((congrArg R.ofAxis e.symm).trans a)
    exact b (e.trans (congrArg R.hub u))
  have t : x = ∑ j, x j • axis F j := by
    ext j; exact (embed_at (f:=id) Function.injective_id x j).symm
  rw [t,map_sum,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_smul,Peel.L₀,offset_axis]
  simp [axis,m j]

end NR15.Flag.Pf.Tag.Setting
