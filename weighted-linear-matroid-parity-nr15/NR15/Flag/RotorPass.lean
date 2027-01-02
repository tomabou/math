import NR15.Flag.RotorLoad
import NR15.Flag.AuxResult

/-! The receipt already pays for the active names and all the
exceptional writes. A single common shift transports the wage. -/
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

local notation "task₀" => (Bundle.delivery V n (Prod.fst (h (R.hub k))))
local notation "list₀" => (Bundle.issued task₀)
local notation "action₀" => (Issue.stage (Roster.board V,black,n))
local notation "act₀" => (Script.marked action₀)
local notation "mask₀" => (Issue.keyOf (Roster.board V,black,n))
local notation "dest₀" => (Bundle.name list₀)

open NR15.Flag.Rotor
local notation "active₀" => (Clipped.query (clip V a₁ j₀ (topPrice R p h k) dest₀ black))
local notation "made₀" =>
  ((action₀,(settings₀,mask₀,fun _ _ => (0:F),fun _ => (0:F)),active₀) : Rotor.Frame F)


include b c
theorem previous {i j : ℕ} (u₀ : act₀ i) (m : Bundle.located X black i j) :
    Rotor.rate made₀ i = Bundle.price X j := by
  obtain ⟨l,w,rfl,v⟩ := b.flagged u₀
  have p := base_leg (r:=b.witness) b.bill.valid (all_arms d u) b.cable c.prior c.ids w
  have t := c.prior.unique_position m p
  change Roster.rate (Roster.board V) (mask₀ _) = _
  rw [v,t]
  change Roster.rate settings₀.1 (wireKey d u l) = _
  rw [b.priced]
  exact c.prior.price _

theorem paid {i j : ℕ} (u₀ : act₀ i) (m : Bundle.located list₀ black i j) :
    Rotor.rate made₀ i = Bundle.price list₀ j + ((h (R.hub k)).1:ℤ) := by
  obtain ⟨l,w,rfl,v⟩ := b.flagged u₀
  have t := new_leg (r:=b.witness) (n:=n) b.bill.valid (all_arms d u) b.cable w
  have eq := (b.store_names c).unique_position m t
  change Roster.rate (Roster.board V) (mask₀ _) = _
  rw [Bundle.account m.1,v,eq]
  rw [cost_at (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.price,b.price]
  exact (sub_add_cancel _ ((h (R.hub k)).1:ℤ)).symm

theorem lawful (a : Arrived q K₀ tag X μ A₀ b) :
    Rotor.Law made₀ X list₀ black n
      ((Linked.tickets (charcoal d) (heavyArms d u) black + 1) *
      (NR15.Root.TF.scale (Fintype.card (Cells d))+6)) := by
  have eq : Bundle.active (block V n μ A₀ (h (R.hub k)).1) black = action₀ := by cases black <;> rfl
  have q₁ := a.flow black
  have q₂ := a.fee black
  rw [eq] at q₁ q₂
  refine ⟨q₁,q₂,(b.store_names c).unique,?_,
    fun _ _ => b.previous c,⟨_,fun _ _ => b.paid c⟩,b.ordered⟩
  exact (b.equal_fee (black:=black)).trans_le q₂.effort

end Core.View
end NR15.Flag.Aux

