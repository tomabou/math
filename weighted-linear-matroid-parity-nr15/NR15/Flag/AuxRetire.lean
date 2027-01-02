import NR15.Flag.AuxView

/-! In the current chart each persistent transfer supplies every
payment certificate needed by the lifetime accounting. -/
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
variable [Nonempty (Wing d u)] (b : View d u addr n V)

include c r in
theorem retire (B : Finset L) : b.Retirement B f τ q := by
  have m := r.calendar
  have p₀ := (Calendar.panel m.data m.active z m.calendar).sound m.safe
  have p₁ := m.calendar.sound (Calendar.lower m.data m.calendar m.safe)
  have p₂ := m.calendar.labels.1.account
  have p₃ := m.calendar.labels.1.forgetful
  obtain ⟨j,y,w⟩ := c.arm
  have t := propagate (r:=b.witness) m.data.saved m.data.odd p₃ p₀ r.here p₁ p₂
    r.good y w b.bill.valid (all_arms d u) b.cable b.dye b.tint b.price
    (NR15.Flag.Ordered.sum (NR15.Flag.Ordered.TF.named d) ∘ b.src)
  intro mark x₀ y₀ i₀ a₁ h₀
  have old : u.val ∈ z.boss ⁻¹' T := by
    change z.boss u.val ∈ T
    rw [show z.boss u.val = k from u.prop]
    exact r.here
  exact NR15.Flag.Ordered.TF.visible (r:=b.witness) (a₀:=a₁) (i₀:=i₀) (t:=h₀)
    m.data.saved m.data.odd p₃ p₀ r.here p₁ p₂ r.good
    b.bill.valid (all_arms d u) b.cable b.dye b.tint b.price t mark r.active
    (m.calendar.unique old) x₀ y₀

end Core
end NR15.Flag.Aux

