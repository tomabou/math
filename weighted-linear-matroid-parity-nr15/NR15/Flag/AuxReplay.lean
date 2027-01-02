import NR15.Flag.AuxCore

/-! A retained heavy transfer needs no replacement solver call. -/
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


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)

    {addr' : Cells d' → ℕ}
    {tag' : L' → ℕ}
    (same : ∀ i, Cloned σ (d i) (d' (I i)))
    (labels : ∀ i, Agreed tag tag' (d i) (d' (I i)))
    (ren : ∀ i, addr' (reindex same i) = addr i)

namespace Core

include c same
include r r' a₀ in
theorem stored : Stores (d' (I u)) X := by
  have e := a₀.link r r' same
  let T := finCongr (same u).width
  refine ⟨c.prior.len.trans (same u).width,c.prior.unique,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := T.surjective i
    exact (e.tone (armCell d u j)).trans (c.prior.color j)
  intro i
  obtain ⟨j,rfl⟩ := T.surjective i
  exact (e.rates (armCell d u j)).trans (c.prior.price j)

include ren
theorem named (i : Wing d' (I u)) :
    X.1.2 (wireKey d' (I u) i) = addr' (pole d' (I u) i) := by
  let j := (finCongr (same u).width).symm (index d' (I u) i)
  have p : reindex same (pole d u (pick d u j)) = pole d' (I u) i := by
    rw [wing_arm,wing_arm]
    change armCell d' (I u) (finCongr (same u).width j) = _
    rw [show finCongr (same u).width j = _ from Equiv.apply_symm_apply _ _]
  rw [← p,ren]
  exact c.name (pick d u j)

include labels
theorem traced (i : Cells d') (h : post d' i ≠ i) :
    TagTree.Valid A₀ n (μ (addr' i)) ((tagsOf i).image tag') (2 + (K₀ ∘ I.symm) i.1) := by
  obtain ⟨⟨l,m⟩,rfl⟩ := (reindex same).surjective i
  have z : post d ⟨l,m⟩ ≠ ⟨l,m⟩ := fun p => h (congrArg (reindex same) p)
  have t : (tagsOf (reindex same ⟨l,m⟩)).image tag' = (tagsOf (d:=d) ⟨l,m⟩).image tag :=
    (labels l).slot (same l) m
  rw [t,ren,show (reindex same ⟨l,m⟩).1 = I l from rfl,Function.comp_apply,I.symm_apply_apply]
  exact c.trace _ z

include r r' a₀ in
theorem transport : Core J d' (I u) addr' (K₀ ∘ I.symm) tag' n X V μ A₀ := by
  have e := a₀.link r r' same
  refine ⟨c.old.replay e a₀.pair r.inside r.work r'.work ren (hub_zero same),
    ?_,?_,?_,c.stored r r' a₀ same,c.ids,c.named same ren,c.traced same labels ren⟩
  · rw [← Fintype.card_congr (reindex same)]
    exact c.thick
  · obtain ⟨i⟩ := c.exists_wing
    exact ⟨pick d' (I u) (finCongr (same u).width (index d u i))⟩
  obtain ⟨i,p,y⟩ := c.arm
  exact ⟨σ i,a₀.arm p y⟩

end Core
end NR15.Flag.Aux

