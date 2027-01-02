import NR15.Flag.OrderedStar
import NR15.Flag.OrderedField

/-! Contacts are zero even for two different displayed arms at the
same child. This uses the actual parent panel and its distinct
child rule. -/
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

open Pf.Tag.Setting NR15.Root
namespace TF
variable {I : Type} [Fintype I] [DecidableEq I]
    {head : I → I} {tip : C → I} {Y : I → Fin N → F}

theorem local_zero {i j : Fin N} (e : z.hubs.ofAxis i = z.hubs.ofAxis j) :
    (contact z).val (axis F i) (axis F j) = 0 := by
  have t : z.pin i = z.pin j := congrArg Subtype.val e
  have v : R.ofAxis i = R.ofAxis j :=
    (z.parent i).symm.trans ((congrArg R.ofAxis t).trans (z.parent j))
  have m : z.K i j = 0 := by
    rw [Peel.K,Matrix.of_apply,ite_eq_left v]
    rw [Peel.pin,Peel.pin,← v] at t
    exact (z.valid _).inside.distinct _ rfl _ v.symm t
  simp [contact_axis,m]

theorem inside_zero {x y : Fin N → F}
    (m : ∀ i, x i ≠ 0 → ∀ j, y j ≠ 0 → z.hubs.ofAxis i = z.hubs.ofAxis j) :
    (contact z).val x y = 0 := by
  have a (x : Fin N → F) : x = ∑ i, x i • axis F i := by
    ext j
    exact (embed_at (f:=id) Function.injective_id x j).symm
  rw [a x,map_sum,LinearMap.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [a y,map_sum]
  apply sum_eq_zero
  intro j _
  by_cases p : x i = 0
  · simp [p]
  by_cases q : y j = 0
  · simp [q]
  simp [map_smul,local_zero (m _ p _ q)]

theorem field [Fintype C] [Fintype L] [DecidableEq C] [DecidableEq F]
    (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
    (step : Step q {i | z.boss i = k} (Recover.restore z.split q z.boss P k)
      (meld z k) (R.hub k))
    (a : Atlas o head tip z.hubs.hub v Y) :
    DNS.Spine.Stars ((contact z).table Y) head := by
  have loc (i : I) : ∃ j, head i = head (tip j) ∧
      ∀ t, Y i t ≠ 0 → z.hubs.ofAxis t = o j := by
    obtain ⟨j,rfl|rfl⟩ := a.full i
    · refine ⟨j,rfl,?_⟩
      rw [a.vector]
      exact fun t u => by_contradiction fun n => u (childAt odd forgetful g j n)
    refine ⟨j,a.idem _,?_⟩
    rw [a.base]
    intro t u
    by_cases w : t = z.hubs.hub (o j)
    · rw [w,z.hubs.own]
    exact (u (by simp [axis,w])).elim
  apply a.stars _ (g.cleared step (vacuum z k))
  intro i j e
  obtain ⟨b,w,l⟩ := loc i
  obtain ⟨d,t,p⟩ := loc j
  have u := (a.same b d).mp (w.symm.trans (e.trans t))
  exact inside_zero fun _ r _ f => (l _ r).trans (u.trans (p _ f).symm)

end TF
end NR15.Flag.Ordered
