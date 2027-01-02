import NR15.Flag.AuxResult
import NR15.Flag.IvoryComplete

/-! Full reuse of a heavy layer including the logical issue,
the numerical receipts, the eligible mark prices and the order
transfers in the current chart. -/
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
variable [Nonempty (Wing d u)] (b : View d u addr n V)

include c r r' same labels ren a₀ in
theorem completed (ok : NR15.Root.TF.Sound F J)
    (a : Arrived q K₀ tag X μ A₀ b) :
    ∃ c' : Core J d' (I u) addr' (K₀ ∘ I.symm) tag' n X V μ A₀,
    letI := c'.exists_wing
    ∃ b' : View d' (I u) addr' n V,
      Arrived q' (K₀ ∘ I.symm) tag' X μ A₀ b' ∧
      AtCell y Y' s' g' (R'.hub k') b'.result ∧
      Cloned σ b.result b'.result ∧ Agreed tag tag' b.result b'.result ∧
      (∀ B, b'.Retirement B f' τ' q') := by
  have c' := c.transport r r' a₀ same labels ren
  let _ := c'.exists_wing
  obtain ⟨b',t⟩ := c'.received r' ok
  refine ⟨c',b',t,arrived r' b' t,?_,?_,c'.retire r' b'⟩
  · exact output_cloned (a₀.link r r' same).toCongruent a₀.pair r.inside a₀.inj
      ren c.inj a t rfl rfl
  exact agreed (u:=(block V n μ A₀ (h (R.hub k)).1).1)
    (v:=(block V n μ A₀ (h' (R'.hub k')).1).1) rfl a.keep t.keep

end Core
end NR15.Flag.Aux

