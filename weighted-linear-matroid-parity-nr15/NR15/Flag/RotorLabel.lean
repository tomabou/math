import NR15.Flag.RotorFitted
import NR15.Flag.RotorLaw

/-! One numerical and one logical description of the addressed
rows. The small-circuit inputs remain immutable, as do physical
pivot labels. -/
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


open NR15.Flag.Numerical
namespace Core.View
variable [Nonempty (Wing d u)] (b : View d u addr n V)
    {W : ∀ i, Fin (d i).n → Fin N → F}
    (covers : ∀ i, Shadow.Shows z.hubs (Drain.before R p h) s i.val (d i) (W i))
    {a₁ : Mem F} (base : ∀ j, a₁ (addr j) = Shadow.source d W j)
    {i₀ : Wing d u}
    (idle : Wires.odd V.2.1 (addr (pole d u i₀)) = false)

variable {B : Type} [AddCommGroup B] [Module F B]
    {φ : Dual F B} {E : (Fin N → F) →ₗ[F] B}
    {G : Mem F} {L₀ : ℕ}
    (top : Nat.log 2 (Lane.count (settings z k u V a₁)+1) ≤ L₀)

    {j₀ : ℕ} {o : Mem ℕ} (inj : Set.InjOn o (range (Wires.len V.2.1.1)))
    {black back : Bool} {live₀ : ℕ → Prop} {keys₀ : Mem ℕ} {G₁ : Mem F}
local notation "basis₀" => (φ ∘ E ∘ Shadow.live d W)
local notation "settings₀" => (settings z k u V a₁)
local notation "payload" => (clip V a₁ j₀ (topPrice R p h k) o black)
local notation "query₀" => (Clipped.query payload)


def valueAt (b : View d u addr n V)
    (W : ∀ i, Fin (d i).n → Fin N → F) (E : (Fin N → F) →ₗ[F] B)
    (φ : Dual F B) (i : Fin b.witness.seq.length) :=
  φ ((E.comp (Shadow.back z)) (Shadow.grow W b.rev i))

structure Present (b : View d u addr n V)
    (W : ∀ i, Fin (d i).n → Fin N → F) (E : (Fin N → F) →ₗ[F] B)
    (φ : Dual F B) (j₀ : ℕ) (black : Bool) (a₁ : Mem F) (o : Mem ℕ)
    (G G₁ : Mem F) (live₀ : ℕ → Prop) (keys₀ : Mem ℕ) (back : Bool) : Prop where
  pin : ¬live₀ j₀ ∧ G j₀ = φ (E (axis F (R.hub k)))
  scope : ∀ j ∈ inputs d u addr V black, ¬live₀ (addr j) ∧
    G (addr j) = φ (E (Shadow.live d W j))
  ordinary : ∀ i, live₀ i → ∃ l : Wing d u,
    Wires.odd V.2.1 (addr (pole d u l)) = false ∧
    (black = true → charcoal d (pole d u l) = true) ∧
    keys₀ i = wireKey d u l ∧
    G i = (if back then b.valueAt W E φ (b.position l) else φ (E (Shadow.live d W (pole d u l)))) ∧
    G₁ i = (if back then φ (E (Shadow.live d W (pole d u l))) else b.valueAt W E φ (b.position l))
  quiet : Journal.unchanged
    (Clipped.query (clip V a₁ j₀ (topPrice R p h k) o black)) live₀ back G G₁
  emitted : back = false → ∀ i : Fin b.witness.seq.length,
    i.val ∈ Numerical.Choice.keys (clip V a₁ j₀ (topPrice R p h k) o black).1.1.2 →
      ¬live₀ (o i.val) ∧ G₁ (o i.val) = b.valueAt W E φ i

end Core.View
end NR15.Flag.Aux

