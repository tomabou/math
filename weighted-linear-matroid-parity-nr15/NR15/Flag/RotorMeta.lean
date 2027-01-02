import NR15.Flag.RotorRows
import NR15.Flag.AuxComplete
import NR15.Flag.OrderedCurrent
import NR15.Flag.OrderedRange
import NR15.Flag.JournalCorrect

/-! The data passed from a heavy layer to the interval engine.
No axis coordinates occur in the numerical settings record. -/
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


def settings (z : Layer R p s h P) (k : H) (u : ChildrenAt z k) (V : Roster.Sheet F)
    (a₁ : Mem F) : Lane.Meta F :=
  NR15.Flag.Ordered.TF.issued (Roster.board V) (Drain.before R p h (R.hub k))
    (Drain.before R p h (z.hubs.hub u.val)) (p (R.hub k)+(h (R.hub k)).1) a₁

def scope (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k)
    (addr : Cells d → ℕ) (V : Roster.Sheet F) :=
  Wires.inScope addr (heavyArms d u) V.2.1

include b
theorem live : Lane.Current (settings z k u V a₁) (wireKey d u i₀) :=
  current (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.price

include covers base idle in
theorem pivot (t : (settings z k u V a₁).2.1 (wireKey d u i₀) ≠ 0) :
    Lane.rangeHit (settings z k u V a₁) (wireKey d u i₀) :=
  pivot_range (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.dye b.tint b.price
    base idle covers t

theorem arranged {f : ℕ → Wing d u} {j : ℕ → ℕ} {m : ℕ}
    (id : ∀ i < m, j i = wireKey d u (f i))
    (r : ∀ i l, i ≤ l → l < m → ordinal d u (f i) ≤ ordinal d u (f l)) :
    Lane.ordered (settings z k u V a₁) m j :=
  NR15.Flag.Ordered.TF.ordered (r:=b.witness) b.bill.valid (all_arms d u) b.cable id r

theorem priced (i : Wing d u) :
    Roster.rate (settings z k u V a₁).1 (wireKey d u i) = grade d u i :=
  rate_at (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.price i

end Core.View
end NR15.Flag.Aux

