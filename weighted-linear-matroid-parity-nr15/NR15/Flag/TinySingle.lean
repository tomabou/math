import NR15.Flag.OrderedRatedLeaf

/-! A two-axis node contains a single physical pair, even if its
frames have changed the orientation many times. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


structure Paired (R : Hubs D H) (k : H) (i : Fin N) : Prop where
  own : R.ofAxis i = k
  diff : i ≠ R.hub k
  only : ∀ j, R.ofAxis j = k → j ≠ R.hub k → j = i

namespace Duplex
variable {j : Fin N} {d : L} {Y : Channel F (Fin N)} {B : Finset L}
    [Fintype U] (c : Calendar A τ f pay s R p h P T Q)
    (u : Safe Q T) (m : k ∈ T) (a : Paired R k i) (w : τ.name i = f d)


include c a w in
theorem one (l : L) (v : l ∈ owners R τ f k) : l = d := by
  apply c.data.unique
  obtain ⟨_,r⟩ := c.data.visible
  have s : R.ofAxis (τ.snd (f l)) = k := by
    have t : R.ofAxis (τ.snd (f l)) = R.ofAxis (τ.fst (f l)) := by
      rw [← home_iff]
      apply r.covers
      exact congrArg τ.snd ((τ.right _).trans (τ.left _).symm)
    exact t.trans v
  by_cases e : τ.fst (f l) = R.hub k
  · have q := a.only _ s (fun g => τ.diff _ (e.trans g.symm))
    exact (τ.right _).symm.trans ((congrArg τ.name q).trans w)
  exact (τ.left _).symm.trans ((congrArg τ.name (a.only _ v e)).trans w)

include c a m w in
theorem single (r : applyAt (Q k) B Y) : B = ∅ ∨ B = {d} := by
  by_cases e : B = ∅
  · exact .inl e
  obtain ⟨_,_,_,z⟩ := r
  have b (l : L) (h : l ∈ B) : l = d := one c a w l ((c.labels.1.account.price k m z).1 h)
  obtain ⟨l,q⟩ := nonempty_iff_ne_empty.mpr e
  right
  ext j
  rw [mem_singleton]
  exact ⟨b _,fun y => (y.trans (b l q).symm).symm ▸ q⟩

include c m in
theorem unique {X} (r : applyAt (Q k) B Y) (z : applyAt (Q k) B X) : Y = X := by
  obtain ⟨a,b,x,r⟩ := r
  obtain ⟨a',b',x',z⟩ := z
  have e := Determined.one c.labels.2 m r z
  have f := (c.labels.1.account.price _ m r).2.trans (c.labels.1.account.price _ m z).2.symm
  subst x' a'
  have shape := c.data.saved.shape c.data.odd
  have eq := c.labels.1.forgetful
  have key := ((shape.real _).bound (Real eq r)).1.forget_side.focus_unique
    ((shape.real _).bound (Real eq z)).1.forget_side (R.hub k)
  rwa [focused shape (Real eq r),focused shape (Real eq z)] at key

end Duplex
end NR15.Flag.Ordered
