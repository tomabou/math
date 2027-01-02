import NR15.Flag.AuxReplay
import NR15.Flag.OrderedVisible
import NR15.Flag.OrderedUnique

/-! A proof-only view of a solver package. The reindexed flag,
its priorities and the selected supports are allowed to depend
on the current chart. -/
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


open NR15.Flag.Pf.Tag.Setting
namespace Core

structure View (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k)
    (addr : Cells d → ℕ) (n : ℕ) (V : Roster.Sheet F) where
  witness : Report d
  formula : Cells d → Cells d → F
  bill : NR15.Root.TF.Reply (input d) (post d) (NR15.Flag.Ordered.TF.start d) (order d)
    (heavyArms d u) addr (charcoal d) (wages d) n witness.seq formula V.2
      (NR15.Root.TF.scale (Fintype.card (Cells d)))
  cable : Linked V addr (heavyArms d u) witness.seq (pole d u) (ordinal d u)
    (wireKey d u) (locus bill.valid (all_arms d u))
  dye : ∀ i, tones d i = tone (charcoal d i)
  tint : ∀ i, witness.tint i = tone (Wires.palette V.2.1.1 i.val)
  price : ∀ i, witness.price i = Wires.rates V.2.1.1 i.val
  src : Fin witness.seq.length → ∀ i, (d i).Slot
  pins : ∀ j, NR15.Flag.Ordered.TF.pins (post d) (address d) (select (unit d) (src j)) =
    (witness.seq.get j).2

variable [Nonempty (Wing d u)] (b : View d u addr n V)

def View.rev : Revision b.witness :=
  revised b.bill.valid (all_arms d u) b.cable b.dye b.tint b.price

def View.position := locus b.bill.valid (all_arms d u)
def View.result :=
  adjustedLedger z k (coords d) b.witness.seq b.rev.cols b.witness.tint b.witness.price
    (NR15.Flag.Ordered.sum (NR15.Flag.Ordered.TF.named d) ∘ b.src)

def View.Retirement (B : Finset L) (f : L → K) (τ : Reprice.Task K N)
    (q : z.Tops → Tagged F (Fin N) L) :=
  markedOn (owners z.hubs τ f) B u.val →
    ∀ (x₀ : Leg (Recover.restore z.split q z.boss P) R.hub k B)
      (y₀ : Leg q z.hubs.hub u.val (partID (owners z.hubs τ f) B u.val))
      (i₀ : Wing d u) (a₁ : Mem F) (t : ℤ),
    Lane.Visible
      (NR15.Flag.Ordered.TF.issued (Roster.board V) (Drain.before R p h (R.hub k))
        (Drain.before R p h (z.hubs.hub u.val)) (p (R.hub k)+(h (R.hub k)).1) a₁)
      (wireKey d u i₀)
      (spot (R:=z.hubs) (Drain.before R p h) t (d u) (index d u i₀) y₀)
      (spot (R:=R) p (t+(h (R.hub k)).1) b.result (b.position i₀) x₀)
      (NR15.Flag.Pf.Tag.Setting.marks (NR15.Flag.Ordered.TF.Children z k) (owners z.hubs τ f) B u.val).card

end Core
end NR15.Flag.Aux

