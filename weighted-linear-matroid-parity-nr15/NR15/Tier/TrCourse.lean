import NR15.Tier.TqActive
import NR15.Tier.SwGrowth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)

local notation "d₀" => Route.delay r₀ o b
local notation "J₀" => Uncut.change (adjusted s d₀ k₀ u₀) (Route.basis r₀ o)
open Skew.Hubs Phys.Reader.Collect Roll
variable {U H : Type} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

variable {t : ℤ}
local notation "L₀" => Route.now r₀ o b
local notation "a₀" => Route.price r₀ o s
local notation "D₀" => exiting G s u₀
local notation "P₁" => Route.price r₀ (o+b)
local notation "Δ" => slack y.rows π init

local notation "q₀" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst z))))
local notation "Lx" => Route.zone r₀ o
local notation "old" => Route.owner r₀ o
local notation "P₀₀" => Route.price r₀ o
local notation "K₀" => adjusted s d₀ k₀ u₀
variable {w : Look A z P₀}


namespace March
open NR15.Chamber Chamber.Pulse NR15.Small.Screen.Dual NR15.Petal Phys.Bands
set_option maxHeartbeats 900000

variable {h : Fin n} {t₀ : ℤ} {cap goal e : ℕ}
  {origin out : Cabinet F} {σ : Option (Fin n × Fin n)}
  {cards : Fin n → Agenda F} {pairs : Fin n → Fin n × Fin n}
  {N : Matrix (Fin n) (Fin n) F} {V : Desk.Work F}
  {lib : Vault.Library F} {I : Small.Screen.Dual.View F}
  {probe : ℕ → Fin n → F}

local notation "dates" => Desk.Clock.count (Desk.times V)
local notation "times" => Prod.snd (Desk.times V)
local notation "fee" => Desk.atTime V
local notation "now" => t₀+(e:ℤ)
local notation "left" => leftTime origin
local notation "long" => elapsed z
local notation "center₀" => center s u₀
local notation "post" => Wedge.home A s

structure Current (τ : Reprice.Task X n) (y : Refill.File F) (π init : Fin n → ℤ)
    (H₀ : Form F (Fin n → F)) (o b : ℕ) (s : Fin n)
    (A : Hubs B H) (z : Cabinet F) (P₀ : H → FamilyOut F (Fin n))
    (G : Matrix (Fin n) (Fin n) F) (t : ℤ) : Prop where
  during : During τ y π init H₀ o b s A z P₀ G t
  stable : Desk.Stable n y.rows z
  neat : Bands.Ordered n z
  bound : Small.Screen.Bounded z
  sides : Preserves G (rowBits n y.rows) (shade n z)

theorem Current.next (u : Current τ y π init H₀ o b s A z P₀ G t) (w : Look A z P₀) :
    Current τ y π init H₀ o b s w.peel.hubs (hopBack z) w.peel.parts
      (TickMatrix w*G) (t+elapsed z) :=
  ⟨u.during.step w,u.stable.next w,u.neat.hop w,Small.Screen.bounded_hop z,tick_side w u.sides⟩

theorem Current.shade_eq (u : Current τ y π init H₀ o b s A z P₀ G t) :
    shade n z = rowBits n y.rows := by
  change Hubs.side (Front.small n (Small.Screen.rows z)) = _
  rw [u.stable.rows]
  funext i; simp [Hubs.side,rowBits]

theorem Current.panel (u : Current τ y π init H₀ o b s A z P₀ G t) :
    Petal.Panel (startHubs A z.1.1) (transport G (K₀)) B.B := by
  obtain ⟨_,p,_⟩ := u.during.basis
  exact Desk.external p

theorem Current.fit (u : Current τ y π init H₀ o b s A z P₀ G t)
    (a : Active w s d₀ t) :
    Fit w post (pending A d₀ t) :=
  a.fit u.during.frame u.during.leg.formation.joined.separated
    u.during.leg.formation.joined.initial u.neat

theorem Current.after (u : Current τ y π init H₀ o b s A z P₀ G t)
    (q : Ground A z (shade n z) h (transport G (K₀)) σ)
    (f : Fire w (shade n z) h) :
    Ground w.peel.hubs (hopBack z) (shade n z) h
      (twist (TickMatrix w) (transport G (K₀))) σ := by
  apply q.next f _ w.next.root.data.color w.next.root.data.mono
  rw [twist_eq]
  change Petal.Panel _ (transport (TickMatrix w) (transport G (K₀))) _
  rw [transport_comp]
  exact (u.next w).panel

structure Limit (z : Cabinet F) (color : Fin n → Bool) (d : Fin n → ℤ) (t : ℤ)
    (cap : ℕ) : Prop where
  pos : 0 < cap
  le : cap ≤ leftTime z
  first : ∀ i, color i = true → t < d i → t+cap ≤ d i
  exact : cap = leftTime z ∨ ∃ i, color i = true ∧ d i = t+cap

end March
end NR15.Radius
