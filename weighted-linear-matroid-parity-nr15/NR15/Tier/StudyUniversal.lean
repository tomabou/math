import NR15.Tier.StudyLaunch
import NR15.Tier.OriginLift
import NR53.DrainSource
/-! With no pending tests all piles of the saturating walk retain
real leaves. There is a tagged realization at both endpoints of every subset. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags NR15.Tier.Origin
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

theorem readable {n : ℕ} {u : Fin n → Fin n → F}
    (q : Function.Surjective (extend (F:=F) u)) (a : Fin n → F) :
    ∃ c, read u c = a := by
  let e := LinearEquiv.ofBijective (extend (F:=F) u) ⟨LinearMap.injective_iff_surjective.mpr q,q⟩
  let r := (dotProductEquiv F (Fin n) a).comp e.symm.toLinearMap
  refine ⟨(dotProductEquiv F (Fin n)).symm r,?_⟩
  funext i
  rw [read,← dotProductEquiv_apply_apply,LinearEquiv.apply_symm_apply]
  change r (u i) = a i
  rw [show u i = e (axis F i) from (extend_axis _ _).symm]
  simp only [r,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    dotProductEquiv_apply_apply,dot_axis]

namespace Witness
variable (b : Witness t x) (a : Mem F)

abbrev tag (t : Stage F) := (Sum.inl : Fin t.pairs → Ordinary.Name t.pairs (∅ : Selection t.rows))
abbrev all := realPairs t.pairs (∅ : Selection t.rows)

theorem raw {U H : Type} [Fintype U] {D : Family F (Fin b.n) U}
    {R : Hubs D H} {P : H → FamilyOut F (Fin b.n)}
    {z : Cabinet F} (s : Stacked R z P) (g : History b.τ b.A b.s z (all (t:=t))) :
    Drain.Data b.A b.τ (tag t) (due t x) R (evalAt b.n z.1.1.1.2)
      (Front.paint b.n z.1.1) (piles b.n z) P Set.univ := by
  obtain ⟨e,w,_,d⟩ := g
  obtain ⟨a,v⟩ := Phys.printed (z:=z) s.root.data
  rw [a,v] at e
  refine ⟨e,s.clean,s.saved,w,paint_odd,Sum.inl_injective,?_,?_⟩
  · intro i _
    cases c : b.τ.name i with
    | inl j => exact ⟨j,rfl⟩
    | inr j => exact (notMem_empty _ j.property).elim
  intro j
  have m := d (.inl j) (mem_image_of_mem (tag t) (mem_univ _))
  rw [leafPrice,a] at m
  exact (b.q.signed j).symm.trans m.symm

theorem data_start (h : b.One a) :
    Drain.Data b.A b.τ (tag t) (due t x) (b.target a) b.price
      (Front.paint b.n (clock t x a).1.1) (piles b.n (clock t x a)) b.P Set.univ :=
  b.raw (z:=clock t x a) (b.begin a h)
    ⟨b.q.filed.trace.physical,b.q.filed.trace.depth,b.q.filed.trace.paint,b.q.filed.trace.fee⟩

end Witness
end NR15.Tier.Study
