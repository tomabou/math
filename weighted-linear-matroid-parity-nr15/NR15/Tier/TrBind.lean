import NR15.Tier.TrLand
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

local notation "c₀" => rowBits n (Refill.File.rows y)
local notation "bo" => leftTime origin + 1
local notation "cursor" => Current τ y π init H₀ o b s A z P₀
local notation "launch₀" => Desk.plan lib I (Fin.val h) cap

local notation "wing" => Wing τ y π init H₀ o b s origin t₀ h G V cards pairs σ

variable {B₁ : Vault.Box F}
local notation "image₀" => Saw I z k (K₀) J G center₀ probe


theorem Current.cmd (u : cursor G t) (v : image₀) :
    Small.Screen.read I.1.1 = Small.Screen.nextCmd z := by
  obtain ⟨_,q,_⟩ := u.during.basis
  have p := v.current.panel
  rw [← u.during.frame.source] at p
  change Small.Screen.read (I.1.1.1,I.1.1.2) = _
  rw [v.current.thin_eq]
  exact Small.Screen.scan_eq u.during.state q p u.bound

structure Packed (τ : Reprice.Task X n) (y : Refill.File F) (π init : Fin n → ℤ)
    (H₀ : Form F (Fin n → F)) (o b : ℕ) (s : Fin n)
    (A : Hubs B H) (z : Cabinet F) (P₀ : H → FamilyOut F (Fin n))
    (G : Matrix (Fin n) (Fin n) F) (t : ℤ) (J : Matrix (Fin n) (Fin n) F)
    (k : ℕ) (probe : ℕ → Fin n → F) (B₁ : Vault.Box F) : Prop where
  cur : Current τ y π init H₀ o b s A z P₀ G t
  data : ∃ lib I, Vault.Good n y.rows lib z.2 ∧
    Saw I z k (adjusted s (Route.delay (Old.replay τ y H₀) o b)
      (onChildren (Route.owner (Old.replay τ y H₀) (o+b)) (Route.contact (Old.replay τ y H₀) o))
      (Route.columns (Old.replay τ y H₀) o b)) J G
      (center s (Route.columns (Old.replay τ y H₀) o b)) probe ∧ B₁ = Vault.pack lib I

local notation "packet" => Packed τ y π init H₀ o b s

theorem Packed.sound (u : packet A z P₀ G t J k probe B₁) : Desk.Sound B₁ := by
  obtain ⟨_,_,a,v,rfl⟩ := u.data
  exact u.cur.stable.sound a u.cur.during.state v

theorem Packed.cmd (u : packet A z P₀ G t J k probe B₁) :
    Small.Screen.read (Vault.expand B₁).1 = Small.Screen.nextCmd z := by
  obtain ⟨_,_,a,v,rfl⟩ := u.data
  exact ((u.cur.stable.store a u.cur.during.state).visible v.current.thin_eq).trans (u.cur.cmd v)

theorem Packed.step (u : packet A z P₀ G t J k probe B₁) (w : Look A z P₀) :
    packet w.peel.hubs (hopBack z) w.peel.parts (TickMatrix w*G) (t+long)
      J k probe (Vault.step B₁) := by
  obtain ⟨lib,I,a,v,rfl⟩ := u.data
  obtain ⟨_,q,_⟩ := u.cur.during.basis
  have p := u.cur.stable.store a u.cur.during.state
  exact ⟨u.cur.next w,_,_,p.ledger v.current.thin_eq (u.cur.cmd v),
    v.next w q u.cur.during.frame.source,p.renew v.current.thin_eq⟩

end March
end NR15.Radius
