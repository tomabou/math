import NR15.Flag.ChamberStage
import NR15.Flag.IronPrice
import NR15.Flag.IronOffer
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



open Chamber NR15.Tier

def enter (g : ℕ) (d : ChildrenAt z k → Ledger F N (Fin m)) (u : ChildrenAt z k)
    (W : Fin N → Fin N → F) (Z : ∀ l, Fin (d l).n → Fin N → F)
    (X : Packet) (t : ℤ) (n : ℕ) : Chamber.Cell F N m :=
  ⟨g+1,z.hubs.hub u.val,W,d u,Z u,X,t,n⟩

def exit (g : ℕ) (W : Fin N → Fin N → F)
    (Z : ∀ l, Fin (d l).n → Fin N → F) (t : ℤ) : Chamber.Cell F N m :=
  ⟨g,head₀,Flood.pump z k W,b.result,Shadow.Screen.grow (Flood.inputs d W Z) (W (R.hub k)) b.rev,list₀,t,n+b.result.n⟩

local notation "start₀" => (enter g d u W Z X t₀ n)
local notation "finish₀" => (exit b g W Z t₁)

include r ws arms c in
theorem enter_live : Chamber.Live x Y s start₀ := by
  refine ⟨r.ledger u,ws u,arms u,c.prior,?_⟩
  intro i
  change Bundle.name X i.val < n
  exact (named c i).trans_lt (c.limit _)

include r ws arms b receipt in
theorem exit_live : Chamber.Live x Y s finish₀ :=
  ⟨Core.arrived r b receipt,Flood.exit r ws,b.delivered r ws arms receipt,
    receipt.keep.toStores,receipt.keep.bound⟩

include r c in
theorem demand_small {l : ℕ} (h₁ : Nat.log 2 N ≤ l) : (event₀).demand ≤ l := by
  have a : (d u).n+1 ≤ N := by
    simpa using (r.ledger u).width (S:=Finset.univ) (by intro i _;simp)
  have e : V.1.1 = (d u).n := by rw [← c.ids];exact c.prior.len
  have g : Lane.count (settings z k u V a₁) ≤ V.1.1 :=
    Cluster.size.trans (Roster.short _)
  exact (Nat.log_mono_right ((Nat.succ_le_succ (g.trans_eq e)).trans a)).trans h₁

end Core.View
end NR15.Flag.Aux
