import NR15.Flag.IronLoad
import NR15.Flag.MarbleNode
import NR15.Flag.MixCarry
/-! A heavy stroke uses the actual hub aliases, the immutable
side arms and the physical rows in the expanded cell. -/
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

    {E : Pullback F N} {uid : Fin N → ℕ} {δ : Sluice.Entry F}
    {t₀ t₁ : ℤ}
    {a₁ : Mem F}
    {alt : Alt A} (h₀ : Tide x A τ f pay s Y alt E 0)
    (v₀ : Level.Sound N x)
    {W : Fin N → Fin N → F} {Z : ∀ l, Fin (d l).n → Fin N → F}
    (ws : ∀ l : ChildrenAt z k, Physical x s (g+1) (z.hubs.hub l.val) W)
    (arms : ∀ l : ChildrenAt z k, Under x (g+1) (z.hubs.hub l.val) s (d l) (Z l))
    (receipt : Core.Arrived q K₀ tag X μ A₀ b)

open Crossing
local notation "head₀" => (R.hub k)
local notation "pre₀" => (z.hubs.hub (Subtype.val u))
local notation "costs₀" => (Drain.before R p h head₀,Drain.before R p h pre₀,topPrice R p h k)
local notation "task₀" => (Bundle.delivery V n (Prod.fst (h (R.hub k))))
local notation "list₀" => (Bundle.issued task₀)
local notation "source₀" => (Flood.inputs d W Z)
local notation "raised₀" => (Shadow.Screen.grow source₀ (W head₀) (View.rev b))
local notation "area₀" => (Level.cell x g head₀)
local notation "center₀" => (Level.cell x (g+1) pre₀)
local notation "new₀" => (Flood.pump z k W)
local notation "height₀" => (Prod.fst (h (R.hub k)) : ℕ)
local notation "packet₀" => (View.result b)
local notation "at₀" => (Flood.atNode x E (g+1) pre₀ W t₀ (d u) (Z u) X n)
local notation "at₁" =>
  (Flood.atNode x E g head₀ new₀ t₁ packet₀ raised₀ list₀ (n+Ledger.n packet₀))


def externalArms (E : Pullback F N) (g : ℕ)
    (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k) (addr : Cells d → ℕ)
    (Z : ∀ l, Fin (d l).n → Fin N → F) : Mix.Reg F N :=
  fun c i v => ∃ l : ChildrenAt z k, ∃ j : Fin (d l).n, l ≠ u ∧
    (c = false ∨ (d l).tint j = 1) ∧ addr (armCell d l j) = i ∧ E (g+1) (Z l j) = v

def capacity (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k) (c : Bool) :=
  (Linked.tickets (charcoal d) (heavyArms d u) c+1)*
    (NR15.Root.TF.scale (Fintype.card (Cells d))+6)

def heavyStroke (x : Cabinet F) (E : Pullback F N) (g : ℕ)
    (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k) (addr : Cells d → ℕ)
    (W : Fin N → Fin N → F) (Z : ∀ l, Fin (d l).n → Fin N → F)
    (t : ℤ) (δ : Sluice.Entry F) (V : Roster.Sheet F) (a₁ : Mem F) (n : ℕ) :
    Station.Stroke F N where
  entry := δ
  start := Flood.beforeAt x E g (R.hub k) W t
  pivot := R.hub k
  effort := capacity d u
  active := support (Bundle.issued (Bundle.delivery V n (h (R.hub k)).1))
  side := externalArms E g d u addr Z
  links := fun i j => ∃ l : ChildrenAt z k, addr (hubCell d l) = i ∧ z.hubs.hub l.val = j
  pair := fun _ _ _ _ _ _ => False
  demand := Nat.log 2 (Lane.count (settings z k u V a₁)+1)

include r arms h₀ v₀ in
theorem side_dark : Mix.dark s (externalArms E g d u addr Z) := by
  rintro _ _ ⟨l,j,_,v,rfl,rfl⟩
  rw [← (v.resolve_left (by decide))]
  exact Flood.under_color h₀ v₀ (arms l) j

include r
theorem incoming : center₀ ⊆ area₀ := fun _ w => r.calendar.beneath r.positive _ w

theorem internal (l : ChildrenAt z k) : z.hubs.hub l.val ∈ area₀ :=
  r.calendar.beneath r.positive _ (r.calendar.enters r.positive l)

include ws arms receipt
theorem delivered : Under x g head₀ s packet₀ raised₀ :=
  Under.from_hub r.own r.sums r.calendar.slice r.positive.le
    (Shadow.Screen.shows_grow (v:=b.rev) r.calendar.data.saved receipt.seen
      (Flood.ready r ws arms) (Flood.pivot r ws))

end Core.View
end NR15.Flag.Aux

