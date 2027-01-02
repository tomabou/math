import NR15.Flag.BundleBlock
import NR15.Root.OneHeavy

/-! Solver-facing description of the distinguished star. -/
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
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

open Bundle NR15.Root.Flag


def hubCell : Cells d := ⟨b,none⟩
def armCell (i : Fin (d b).n) : Cells d := ⟨b,some i⟩
def heavyArms := univ.image (armCell d b)

theorem wing_arm (i : Wing d b) : pole d b i = armCell d b (index d b i) := by
  rcases i with ⟨_|j,u⟩
  · exact (u rfl).elim
  rfl

theorem arm_inj : Function.Injective (armCell d b) := by
  intro i j h
  exact Option.some.inj (eq_of_heq (Sigma.mk.inj h).2)

theorem arm_size : #(heavyArms d b) = (d b).n := by
  rw [heavyArms,card_image_of_injective _ (arm_inj d b),card_univ,Fintype.card_fin]

theorem all_arms (i : Wing d b) : pole d b i ∈ heavyArms d b :=
  mem_image.mpr ⟨_,mem_univ _,(wing_arm d b i).symm⟩

theorem exposed_arms (i : Cells d) (v : i ∈ heavyArms d b) : ∃ j, pole d b j = i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp v
  exact ⟨pick d b j,rfl⟩

theorem hub_unexposed : hubCell d b ∉ heavyArms d b := by
  intro v
  obtain ⟨j,_,e⟩ := mem_image.mp v
  exact Option.some_ne_none _ (eq_of_heq (Sigma.mk.inj e).2)

theorem heavy_star :
    UnitStar (post d) (hubCell d b) (insert (hubCell d b) (heavyArms d b)) := by
  refine ⟨rfl,?_⟩
  intro j
  rw [mem_insert]
  constructor
  · rintro (rfl|m)
    · rfl
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    rfl
  rcases j with ⟨a,i⟩
  intro h
  have r : a = b := congrArg Sigma.fst h
  subst a
  rcases i with _|j
  · exact .inl rfl
  exact .inr (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

theorem thick (w : Work d) (c : 2 ≤ Fintype.card (Cells d) - 1) :
    insert (hubCell d b) (heavyArms d b) = univ → start d (hubCell d b) ≠ 0 := by
  intro t
  apply NR15.Root.TF.nontrivial w.stars w.saturated (hub_unexposed d b) (heavy_star d b) _ t
  rw [← card_univ,← t,card_insert_of_notMem (hub_unexposed d b)] at c
  exact one_lt_card_iff_nontrivial.mp (by omega)

end TF
end NR15.Flag.Ordered

