import NR15.Flag.AuxComplete
import NR15.Flag.WarmTag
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
  {x : Cabinet F} {g : ℕ}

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
  {y : Cabinet F} {g' : ℕ}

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
variable [Nonempty (Wing d u)] (b : View d u addr n V)


variable {K₁ : ChildrenAt z' k' → ℕ} {A₁ : TagTree.Array}
    (larger : ∀ i, K₀ i ≤ K₁ (I i))
    (old : TagTree.Agrees A₀ A₁ n)

include c r r' a₀ same labels ren larger old
theorem prolonged : Core J d' (I u) addr' K₁ tag' n X V μ A₁ := by
  have t := c.transport r r' a₀ same labels ren
  refine ⟨t.old,t.thick,t.exists_wing,t.arm,t.prior,t.ids,t.name,?_⟩
  intro i h
  apply (t.trace i h).grow old le_rfl
  have e := larger (I.symm i.1)
  rw [Equiv.apply_symm_apply] at e
  exact Nat.add_le_add_left e _

variable [Nonempty (Wing d' (I u))]
    (receipt : Arrived q K₀ tag X μ A₀ b)
    (later : TagTree.Agrees (block V n μ A₀ (h (R.hub k)).1).2.2 A₁ (n+b.result.n))
    (len : (h' (R'.hub k')).1 = (h (R.hub k)).1)

include b receipt later len
theorem carried (ok : NR15.Root.TF.Sound F J) :
    Core J d' (I u) addr' K₁ tag' n X V μ A₁ ∧
    block V n μ A₁ (h' (R'.hub k')).1 =
      ((block V n μ A₀ (h (R.hub k)).1).1,(block V n μ A₀ (h (R.hub k)).1).2.1,A₁) ∧
    ∃ b' : View d' (I u) addr' n V,
      Arrived q' K₁ tag' X μ A₁ b' ∧
      Cloned σ b.result b'.result ∧ Agreed tag tag' b.result b'.result := by
  have q₀ := prolonged r r' a₀ c same labels ren larger old
  have low : TagTree.Agrees (block V n μ A₀ (h (R.hub k)).1).2.2 A₁
      (n+Bundle.count (block V n μ A₀ (h (R.hub k)).1).1) := by
    rw [receipt.keep.len]
    exact later
  have eq := congruent low
  obtain ⟨b',t⟩ := q₀.received r' ok
  refine ⟨q₀,by rw [len];exact eq,b',t,?_,?_⟩
  · exact output_cloned (a₀.link r r' same).toCongruent a₀.pair r.inside a₀.inj
      ren c.inj receipt t rfl rfl
  have sameTags : (block V n μ A₁ (h' (R'.hub k')).1).2.2 = A₁ := by rw [len,eq]
  have tag₁ := t.keep
  rw [sameTags] at tag₁
  exact agreed (u:=(block V n μ A₀ (h (R.hub k)).1).1)
    (v:=(block V n μ A₁ (h' (R'.hub k')).1).1) rfl
    (receipt.keep.grow later le_rfl le_rfl) tag₁

end Core
end NR15.Flag.Aux
