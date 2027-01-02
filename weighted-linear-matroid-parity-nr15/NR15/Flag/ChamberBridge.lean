import NR15.Flag.ChamberIron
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ} {a : Node N}

open NR15.Flag.Ordered.TF
variable [DecidableEq F] [Fintype U]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N (Fin m)}
    {u : ChildrenAt z k}
    (r : Scene x A τ f pay Y g T z q k d)
open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : (Fin m) → ℕ}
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

variable {D₀ : Mem (Pulse.Event F)} {O r₁ : ℕ} {back black : Bool}
    {S : Set ℕ} {G : Mem F} {φ : Dual F (Fin N → F)}
    (base : ∀ i, a₁ (addr i) = Shadow.Screen.read d (Flood.inputs d W Z) i)
    (triggered : δ.1 = trigger (Bundle.delivery V n (h (R.hub k)).1,
      (Drain.before R p h (R.hub k), Drain.before R p h (z.hubs.hub u.val),
        topPrice R p h k),a₁,δ.2.2.1) t₀)
    (link : E g = (E (g+1)).comp (Shadow.back z))
    (separate : ∀ i, δ.2.2.1 ≠ addr i)
local notation "event₀" => (heavyStroke x E g d u addr W Z t₀ δ V a₁ n)
local notation "mark₀" => (Prod.fst (Prod.snd (Prod.snd δ)))



open Chamber NR15.Tier Station.Menu
local notation "start₀" => (enter g d u W Z X t₀ n)
local notation "finish₀" => (exit b g W Z t₁)
variable {q₀ : Fold.Slot x} {J₀ l : ℕ} {cart : Wharf.Form F}
    {item : ChildrenAt z k → ℕ} {offer : Black}
    (shape : Wharf.Spec cart d item u (Ridge.rank v₀ q₀))
    (lbl : addr = Wharf.addr cart d item)
    (pivot : δ.2.2.1 = Wharf.pin cart.2)
    (openAt : n = Wharf.beginAt cart.2)
    (cap : N ≤ Wharf.N cart.2)
    (h₁ : Deck.Source d (colorAt z k) (feeAt z k) item addr offer.1)
    (chosen : offer.2.1 = item u)
    (routes : ∀ l, offer.2.2 (addr (hubCell d l)) = uid (z.hubs.hub l.val))
    (live : X = (Deck.row offer.1 (item u)).2)
    (f₀ : ∀ c, Linked.tickets (charcoal d) (heavyArms d u) c ≤
      #(Ridge.fringe v₀ q₀ c)+1)
    (h₂ : NR15.Root.TF.scale (Fintype.card (Cells d))+6 ≤ J₀)
    (test : Nat.log 2 N ≤ l)
    (belt : (Level.cell x g (R.hub k)) ⊆ ↑(Fold.Body v₀ q₀))
    (phase : Beam.Phase uid ((heavyStroke x E g d u addr W Z t₀ δ V a₁ n)).start ((Flood.atNode x E g (R.hub k) (Flood.pump z k W) t₁ (View.result b) (Shadow.Screen.grow (Flood.inputs d W Z) (W (R.hub k)) (View.rev b)) (Bundle.issued (Bundle.delivery V n (Prod.fst (h (R.hub k))))) (n+Ledger.n (View.result b)))).chart δ (R.hub k))
    (grow : t₁ = t₀+((Prod.fst (h (R.hub k)) : ℕ) : ℤ))

include r c h₀ v₀ ws arms receipt base triggered link separate shape lbl pivot openAt
include cap h₁ chosen routes live f₀ h₂ test belt phase grow
theorem stage :
    Chamber.Stage s uid E Y τ f v₀ q₀ (Wharf.N cart.2) J₀ l start₀ finish₀
      event₀ (Station.Menu.black F offer) := by
  have prev : support X false ⊆ Zone.arms (Wharf.N cart.2) (Ridge.rank v₀ q₀) := by
    rw [live]
    exact shape.support (lbl ▸ h₁)
  have w := b.heavy_step r c h₀ v₀ ws arms receipt base triggered link separate phase
  have n₁ : b.result.n + 1 ≤ N := by
    simpa using (Core.arrived r b receipt).width (S:=Finset.univ) (by intro i _;simp)
  have gr : n + b.result.n ≤ n + 2*Wharf.N cart.2 := by omega
  refine ⟨w,protected_heavy shape lbl pivot w prev openAt gr rfl,prev,
    offered r h₁ chosen routes,costed h₁ f₀ h₂,demand_small r c test,
    enter_live r c ws arms,b.exit_live r ws arms receipt,?_,belt⟩
  change Pulse.Face.Safe x Y τ f _ _ δ.1
  rw [triggered,grow]
  exact Core.View.safe r c b a₁ _ t₀

end Core.View
end NR15.Flag.Aux
