import NR15.Flag.CopperShape
import NR15.Flag.CopperBill
import NR15.Flag.AuxResult
/-! The actual solver run supplies the stored core and the emitted
tag tree. The core remains usable after a rank-preserving cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR15.Flag.Ordered NR15.Run NR15.Flag.Numerical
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
open Ordered.TF
variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L} {b : ↥(TF.Children z k)}

open Bundle NR15.Root.Flag



variable {w : Cells d → Fin N → F} {Z : Fin N → F} {u : Bench F}
    {v : ChildrenAt z k → ℕ} {j : Cells d → ℕ}
    {B : Wedge.Form F (Fin N → F)}
    {E : (Fin N → F) →ₗ[F] (Fin N → F)}
    {α : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {P₀ Q₀ : Mix.Reg F N} {loc : Cells d → ℕ}


local notation "threshold₀" => (Drain.before R p h (R.hub k))
local notation "height₀" => (Prod.fst (h (R.hub k)))
local notation "source₀" => (source u)
local notation "job₀" => (request u)
local notation "desk₀" => (desk (bar u))
local notation "heavy₀" => (heavyArms d b)
local notation "mass₀" => (NR15.Root.TF.mass heavy₀ (charcoal d))


open NR53.Phys.Bands
variable [Fintype U] {x : Cabinet F} {g : ℕ} {Y : Publication F N L}
    (r : Scene x A τ f pay Y g T z q k d)
    (a₀ : Setup d b v j loc α tag u)
    (docked : TF.Docked d b v j α tag (request u))
    {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (thick : 2 ≤ Fintype.card (Cells d) - 1)
    (arm : ∃ i ∈ stems z b.val, i ≠ R.hub k)
    [Nonempty (Wing d b)]

local notation "fee₀" => (NR15.Root.TF.fee heavy₀ (charcoal d) (Fintype.card (Cells d)))

include r a₀ docked ok thick arm
theorem issued :
    ∃ y : Reply F, Runs J u y fee₀ ∧ y.1.2 = basis u ∧
      Core J d b j α tag u.2.2.1.1 (Deck.chosen job₀).2 y.1.1 y.2.1 u.2.2.2 ∧
      y.2.2 = Core.block y.1.1 u.2.2.1.1 y.2.1 u.2.2.2 height₀ ∧
      TagTree.Agrees u.2.2.2 y.2.2.2.2 u.2.2.1.1 := by
  have c := docked.prepare
  have m := r.calendar
  have v := (c.represents r.good r.binary r.work).valid m.data m.active m.calendar
    m.safe r.here r.good r.binary thick
  obtain ⟨s,z₁,t,run,h⟩ := ok v le_rfl
  have w := Relay.cost (c.sized (Fintype.card (Cells d))) h
    (tag_width h.valid.correct.size h.valid.supports h.accepted)
  have p : cost u ≤ fee₀ := by
    rw [NR15.Root.TF.fee]
    exact a₀.mass_le.trans ((Nat.mul_comm 4 mass₀).trans_le
      (Nat.mul_le_mul_left _ (Relay.scale_le _)))
  refine ⟨result u s,⟨_,_,_,run,le_rfl,w,Nat.cast_le.mpr p,rfl⟩,rfl,?_,?_,?_⟩
  · exact Core.create c thick inferInstance arm run r
  · change Relay.done (relay u) s = Core.block (Relay.answer (relay u) s)
      (Relay.limit (relay u)) (Relay.labels (relay u)) (Relay.old (relay u)) _
    unfold Relay.done Relay.envelope
    rw [show Relay.height (relay u) = height₀ from a₀.duration]
    rfl
  exact TagTree.intact (Bundle.batch (Relay.envelope (relay u) s))

end NR15.Flag.Aux.Copper
