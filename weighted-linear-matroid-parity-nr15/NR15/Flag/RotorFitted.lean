import NR15.Flag.RotorPull
import NR15.Flag.BlockOutside

/-! Combined residual pass. Gate inputs are the small support
even for the full-colour computation. -/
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


def topPrice (R : Hubs D H) (p : Fin N → ℤ) (h : Fin N → Pile F) (k : H) :=
  p (R.hub k)+(h (R.hub k)).1

def clip (V : Roster.Sheet F) (a₁ : Mem F) (j : ℕ) (t : ℤ) (o : Mem ℕ)
    (black : Bool) : Clipped F :=
  (if black then Numerical.Packet.intersected V.2.1 a₁ j o else
     Numerical.Packet.outside V.2.1 a₁ j o,t,Wires.rates V.2.1.1)

def inputs (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k)
    (addr : Cells d → ℕ) (V : Roster.Sheet F) (black : Bool) :=
  if black then scope d u addr V ∩ {i | charcoal d i = true} else scope d u addr V

variable (j₀ : ℕ) {o : Mem ℕ} (inj : Set.InjOn o (range (Wires.len V.2.1.1)))
    (black : Bool)
local notation "payload" => (clip V a₁ j₀ (topPrice R p h k) o black)

include b in
theorem keys :
    Numerical.Choice.keys payload.1.1.2 =
      if black then (Wires.residual addr (heavyArms d u) V.2.1).filter
        (fun i => Wires.palette V.2.1.1 i) else Wires.residual addr (heavyArms d u) V.2.1 := by
  cases black
  · exact Numerical.Packet.outside_keys b.bill.valid.small
  exact Numerical.Packet.intersect_keys b.bill.valid.small

include b c inj base in
theorem fitted : Shadow.Fitted d W b.rev addr (inputs d u addr V black) payload := by
  refine ⟨?_,c.inj,rfl,fun i => (b.price i).symm,?_,?_⟩
  · cases black
    · exact Numerical.Packet.valid_outside b.bill.valid.correct b.bill.valid.small base inj
    exact Numerical.Packet.valid_intersect b.bill.valid.correct b.bill.valid.small base inj
  · rw [b.keys j₀ black,← b.bill.valid.correct.size]
    split
    · exact Subset.trans (filter_subset _ _) sdiff_subset
    exact sdiff_subset
  intro i t
  rw [b.keys j₀ black] at t
  apply b.cable.leftover b.bill.valid
  split at t
  · exact (mem_filter.mp t).1
  exact t

end Core.View
end NR15.Flag.Aux

