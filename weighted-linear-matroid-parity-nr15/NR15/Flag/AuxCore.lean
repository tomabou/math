import NR15.Flag.AuxSide

/-! A persistent heavy transfer. The only solver result is the
same numerical package first issued at the creation of this layer. -/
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
structure Core (J : Relay.Solver F) (d : ChildrenAt z k → Ledger F N L)
    (u : ChildrenAt z k) (j : Cells d → ℕ)
    (K₀ : ChildrenAt z k → ℕ) (tag : L → ℕ)
    (n : ℕ) (X : Packet) (V : Roster.Sheet F) (μ : Mem ℕ) (A₀ : TagTree.Array) : Prop where
  old : ReceiptAt J d u j n V.2
  thick : 2 ≤ Fintype.card (Cells d) - 1
  exists_wing : Nonempty (Wing d u)
  arm : ∃ i ∈ stems z u.val, i ≠ R.hub k
  prior : Stores (d u) X
  ids : X.1 = V.1
  name : ∀ i, X.1.2 (wireKey d u i) = j (pole d u i)
  trace : ∀ i : Cells d, post d i ≠ i →
    TagTree.Valid A₀ n (μ (j i)) ((tagsOf i).image tag) (2 + K₀ i.1)

variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)

namespace Core
include c
theorem inj : Function.Injective addr := by
  obtain ⟨x,v,_⟩ := c.old
  exact v.stored.inj

theorem limit (i : Cells d) : addr i < n := by
  obtain ⟨x,v,p,_⟩ := c.old
  exact lt_of_lt_of_eq (v.less i) p

omit c in
theorem create
    {p₀ : Relay.Input F}
    (b : Ready d u addr K₀ tag p₀)
    (sz : 2 ≤ Fintype.card (Cells d) - 1)
    (w : Nonempty (Wing d u)) (a : ∃ i ∈ stems z u.val, i ≠ R.hub k)
    {v : Loom.Package F} {t : ℕ}
    (res : J.Runs (Relay.request p₀) v t)
    (seen : Scene x A τ f pay Y g T z q k d) :
    Core J d u addr K₀ tag (Relay.limit p₀) (Relay.heavy p₀) (Relay.answer p₀ v)
      (Relay.labels p₀) (Relay.old p₀) :=
  ⟨⟨_,b.represents seen.good seen.binary seen.work,rfl,t,res⟩,
    sz,w,a,b.prior,rfl,b.name,b.trace⟩

end Core
end NR15.Flag.Aux

