import NR15.Flag.OrderedRead
import NR15.Tier.Best

/-! Neutrality of the physical support table follows from the
vanishing vacuum on nonempty words of nonunit columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR53.Wedge NR53.Skew NR15.Root.Flag NR15.Tier.Tree Finset Submodule Module
open scoped Classical
variable {F I N H C : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [Fintype C] [DecidableEq N] [Fintype N] {A : Wedge.Form F (N → F)}
  {d : Dual F (N → F)} {o : C → H} {stem : H → N} {v : C → N → F}
  {h : I → I} {ρ : I → ℕ} {tip : C → I} {L : I → N → F}
  {a b : Choice o} {S : Finset I}

open NR15.Root
variable {x : Dual F (N → F)}

namespace Atlas
variable (q : Atlas o h tip stem v L)
include q

theorem stars (inside : ∀ i j, h i = h j → A.table L i j = 0)
    (m : Heavy.cleared A o stem v) : DNS.Spine.Stars (A.table L) h := by
  refine ⟨A.table_alt _,q.idem,?_,inside,?_⟩
  · intro i
    obtain ⟨j,rfl|rfl⟩ := q.full i
    · exact ⟨tip j,rfl,q.leg j⟩
    rw [q.idem]
    exact ⟨tip j,rfl,q.leg j⟩
  intro S e ne ns
  obtain ⟨a,rfl⟩ := q.decode e
  have z : a ≠ choices o := by
    intro eq
    rw [eq] at ne
    have g := (q.nonempty _).mp ne
    simpa [choices] using g
  obtain ⟨l,t,r,u⟩ := q.realization a
  have b := (A.paired (L ∘ Subtype.val) t r).mpr (Schur.nonsingular_iff.mp ns)
  rw [u] at b
  exact b (m _ z)

variable {Y : Type} {source : Y → Choice o} {ord : Y → Y → Prop}

theorem guide (g : DNS.Spine.Stars (A.table L) h)
    (onto : Function.Bijective source)
    (order : ∀ a b, ord a b →
      Weak h ρ (pins h tip (source a)) (pins h tip (source b))) :
    Guide (Realizes (A.table L) h univ (d ∘ L)) h ρ (Wedge.extend L)
      (pins h tip ∘ source) ord (responseOn A d (letter o stem v) ∘ source) := by
  refine ⟨q.faithful.comp onto.1,order,?_,fun x a => q.wins g (source a)⟩
  intro x S e
  obtain ⟨a,rfl⟩ := q.decode e.hit.1.2.1
  obtain ⟨b,rfl⟩ := onto.2 a
  exact ⟨b,rfl⟩

end Atlas
end NR15.Flag.Ordered.TF
