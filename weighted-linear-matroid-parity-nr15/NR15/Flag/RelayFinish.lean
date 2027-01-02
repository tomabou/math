import NR15.Flag.RelaySetup
import NR15.Flag.RelayPaid

/-! Availability and time bound for the physical slot implementation
with arbitrary solver respecting the root interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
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
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

open Bundle NR15.Root.Flag

variable [Fintype U] {d b}
    (a₀ : Data A τ f pay R p s h P T)
    (e₀ : ∃ i, (h i).2.1 ≠ 0)
    (cal : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (rk : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    {j : Fin N} (member : j ∈ stems z b.val) (diff : j ≠ R.hub k)
    {e : Cells d → ℕ} {K₀ : ↥(TF.Children z k) → ℕ} {tag : L → ℕ}
    {x : Relay.Input F} (r : Ready d b e K₀ tag x)
    {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (sz : 2 ≤ Fintype.card (Cells d) - 1)
    {n : ℕ} (le : Fintype.card (Cells d) ≤ n)
local notation "G₀" => heavyArms d b
local notation "t₀" => NR15.Root.TF.fee (G₀) (charcoal d) n


include a₀ e₀ cal safe m good rk binary member diff r ok sz le in
theorem Ready.finish [Nonempty (Wing d b)] :
    ∃ y C, Relay.Runs J x y (t₀) ∧
      Receipt d q e (G₀) (Relay.heavy x) y (Relay.limit x) (NR15.Root.TF.scale n) K₀ tag C ∧
      TagTree.Agrees (Relay.old x) y.2.2 (Relay.limit x) ∧ C.n + 1 = Fintype.card (Cells d) := by
  have w := work good a₀.odd cal.labels.1.forgetful a₀.saved
    ((Calendar.panel a₀ e₀ z cal).sound safe) m (cal.sound (Calendar.lower a₀ cal safe))
  have t := (r.represents good binary w).valid a₀ e₀ cal safe m good binary sz
  obtain ⟨s,v,f,step,h⟩ := ok t le
  have c := Relay.cost (r.sized n) h (tag_width h.valid.correct.size h.valid.supports h.accepted)
  obtain ⟨C,t⟩ := complete (σ:=Relay.answer x s) a₀ e₀ cal safe m good rk binary member diff
    (all_arms d b) (exposed_arms d b) r.layout.inj r.less r.prior rfl r.name h r.trace
  have p : Relay.Runs J x (Relay.done x s) (t₀) := ⟨_,_,_,step,le_rfl,c,rfl⟩
  refine ⟨_,C,p,?_,TagTree.intact (Bundle.batch (Relay.envelope x s)),?_⟩
  · unfold Relay.done Relay.envelope
    rw [r.height]
    exact t
  rw [← t.keep.len]
  exact (congrArg Nat.succ h.valid.correct.size).trans h.accepted.size

end TF
end NR15.Flag.Ordered

