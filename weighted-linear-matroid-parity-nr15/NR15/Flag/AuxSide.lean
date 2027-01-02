import NR15.Flag.AuxRelation

/-! The two local strategies require alignment of the old heavy
arm, and of all children that contribute white dyads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)

namespace Relation
include a₀

theorem origin {l : ChildrenAt z k} (y : z'.hubs.ofAxis j' = (I l).val) :
    ∃ i ∈ grove R k, z.hubs.ofAxis i = l.val ∧ σ i = j' := by
  have w : j' ∈ grove R' k' := by
    change R'.ofAxis j' = k'
    rw [← z'.belongs,y]
    exact (I l).prop
  obtain ⟨i,m,rfl⟩ := a₀.onto _ w
  let l₀ : ChildrenAt z k := ⟨z.hubs.ofAxis i,(z.belongs _).trans m⟩
  have e : l₀ = l := I.injective (Subtype.ext ((a₀.children _ m l₀ rfl).symm.trans y))
  exact ⟨i,m,congrArg Subtype.val e,rfl⟩

theorem white
    (plain : ∀ i : ChildrenAt z k, i ≠ u → ∀ j, z.hubs.ofAxis j = i.val → s j = -1) :
    ∀ i : ChildrenAt z' k', i ≠ I u → ∀ j, z'.hubs.ofAxis j = i.val → s' j = -1 := by
  intro i n j m
  obtain ⟨i,rfl⟩ := I.surjective i
  obtain ⟨y,t,l,rfl⟩ := a₀.origin m
  rw [a₀.shade y t,plain i (fun e => n (congrArg I e)) y l]

theorem arm (l : j ∈ stems z u.val) (q : j ≠ R.hub k) :
    σ j ∈ stems z' (I u).val ∧ σ j ≠ R'.hub k' := by
  have h : j ∈ grove R k :=
    (z.belongs _).symm.trans ((congrArg z.boss l.1).trans u.prop)
  have e : z.hubs.hub u.val ∈ grove R k :=
    (z.belongs _).symm.trans ((congrArg z.boss (z.hubs.own _)).trans u.prop)
  refine ⟨⟨a₀.children _ h _ l.1,?_⟩,?_⟩
  · exact fun t => l.2 (a₀.inj h e (t.trans (a₀.heads u)))
  exact fun t => q (a₀.inj h (R.own _) (t.trans a₀.pair.pin))

end Relation
end NR15.Flag.Aux
