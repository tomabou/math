import NR15.Flag.CanvasFit
import NR15.Flag.IronOffer
import NR15.Root.Trim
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

variable {D₀ : Mem (Pulse.Event F)} {O r₁ : ℕ} {back black : Bool}
    {S : Set ℕ} {G : Mem F} {φ : Dual F (Fin N → F)}
    (base : ∀ i, a₁ (addr i) = Shadow.Screen.read d (Flood.inputs d W Z) i)
    (triggered : δ.1 = trigger (Bundle.delivery V n (h (R.hub k)).1,
      (Drain.before R p h (R.hub k), Drain.before R p h (z.hubs.hub u.val),
        topPrice R p h k),a₁,δ.2.2.1) t₀)
    (link : E g = (E (g+1)).comp (Shadow.back z))
    (safe : ∀ i, δ.2.2.1 ≠ addr i)
local notation "event₀" => (heavyStroke x E g d u addr W Z t₀ δ V a₁ n)
local notation "mark₀" => (Prod.fst (Prod.snd (Prod.snd δ)))

open Station.Menu
variable {y₀ : Black} {v : ChildrenAt z k → ℕ}

theorem black_ids
    (h₁ : Deck.Source d (colorAt z k) (feeAt z k) v addr y₀.1)
    (β γ ζ : Bool) :
    (select (Station.Menu.black F y₀) β γ ζ).1 ≤
      Linked.tickets (charcoal d) (heavyArms d u) γ := by
  let χ := charcoal d
  let S := Linked.keptInputs Finset.univ χ γ
  let T := Linked.keptInputs (heavyArms d u) χ γ
  have sub : T ⊆ S := filter_subset_filter _ (subset_univ _)
  have ok : Linked.tickets (charcoal d) (heavyArms d u) γ = #(S \ T) :=
    (card_sdiff_of_subset sub).symm
  let q := (NR15.Root.DNS.names v).filter (fun i => Station.Menu.keep γ ζ y₀ i = true)
  have sizes : (remaining γ ζ y₀).1 = #q :=
    (NR15.Root.DNS.Chain.take_lists h₁.list (Station.Menu.keep γ ζ y₀)).2
  rw [black_get,ok]
  change (remaining γ ζ y₀).1 ≤ _
  rw [sizes]
  have m : q ⊆ (S \ T).image (fun w => v w.1) := by
    intro i g
    obtain ⟨l,o⟩ := mem_filter.mp g
    obtain ⟨j,_,rfl⟩ := mem_image.mp l
    rw [Station.Menu.keep,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',h₁.color] at o
    refine mem_image.mpr ⟨hubCell d j,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,o.1⟩,?_⟩,rfl⟩
    intro y
    have h₀ := (mem_filter.mp y).1
    have t : u = j := by
      obtain ⟨k₀,_,p₀⟩ := mem_image.mp h₀
      exact congrArg Sigma.fst p₀
    rw [← t] at h₀
    exact hub_unexposed d u h₀
  exact (card_le_card m).trans card_image_le

open NR15.Tier
variable {q₀ : Fold.Slot x} {z₀ : Level.Sound N x}
theorem costed
    (h₁ : Deck.Source d (colorAt z k) (feeAt z k) v addr y₀.1)
    (f₀ : ∀ c, Linked.tickets (charcoal d) (heavyArms d u) c ≤
      #(Ridge.fringe z₀ q₀ c)+1)
    {M₀ : ℕ} (h₂ : NR15.Root.TF.scale (Fintype.card (Cells d))+6 ≤ M₀) :
    Cloth.Costed z₀ q₀ M₀ event₀ (Station.Menu.black F y₀) := by
  have bound (c) : Linked.tickets (charcoal d) (heavyArms d u) c+1 ≤
      Ridge.piece z₀ q₀ c := Nat.succ_le_succ (f₀ c)
  constructor
  · intro γ
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (bound γ) h₂
  intro β γ ζ
  exact ((Nat.succ_le_succ (black_ids (u:=u) (y₀:=y₀) h₁ β γ ζ)).trans
    (bound γ)).trans (Nat.le_mul_of_pos_left _ (by omega))

end Core.View
end NR15.Flag.Aux

