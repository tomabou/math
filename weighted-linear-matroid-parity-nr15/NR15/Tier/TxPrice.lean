import NR15.Tier.TxGate
import NR15.Tier.TxTrace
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

local notation "packet" => Packed τ y π init H₀ o b s

open NR15.TwinTree
local notation "stage₀" => Current τ y π init H₀ o b s A z P₀ G t

local notation "hole" => released d₀ t

local notation "reservations" => tickets d₀ c₀ L₀ Δ
local notation "reserve" => Hold w (block r₀ o s) s P₀₀ G

variable {R : Hint} {x₁ : Seat F}
local notation "data₀" => Packed τ y π init H₀ o b s A z P₀ G t J k probe


def rate (n a k : ℕ) :=
  ((a:ℝ)+1)*((n:ℝ)+1) + ((k:ℝ)+1)*((n:ℝ)+1) + Desk.bill n

theorem Packed.rate (u : data₀ B₁) : Desk.charge B₁ = rate n y.rows k := by
  have l : Small.Screen.cols (Vault.expand B₁).1.1 = n :=
    (congrArg (fun d : Drive F => d.1.1.1.1) u.head.1).trans u.cur.during.state.root.data.length
  have r : Small.Screen.rows (Vault.expand B₁).1.1 = y.rows :=
    (congrArg (fun d : Drive F => d.1.1.1.2) u.head.1).trans u.cur.stable.rows
  have m : (Vault.expand B₁).2.1 = k := u.head.2
  rw [Desk.charge,Small.Screen.fee,Small.Screen.cost,r,l,m,u.sound.size,l]
  rfl

theorem Packed.left (u : data₀ B₁) (R : Hint) : rem (B₁,R) = leftTime z :=
  (congrArg (fun d : Drive F => d.2.2.1) u.head.1).trans rfl

theorem stored_le (x : Seat F) : rounds (transit x) ≤ rounds x + 2 := by
  change Vault.rounds (pre x).1.2 + 1 ≤ _
  unfold pre
  split
  · exact le_rfl
  exact Nat.le_succ _

theorem Packed.admissible {U₁ H₁ : Type} [Fintype U₁] {B₂ : Family F (Fin n) U₁}
    {A₁ : Hubs B₂ H₁} {z₁ : Cabinet F} {Qout : H₁ → FamilyOut F (Fin n)}
    {G₁ : Matrix (Fin n) (Fin n) F} (u : data₀ B₁)
    (p : packet A₁ z₁ Qout G₁ (t+e) J k probe (pre (B₁,R))) (w₁ : Look A₁ z₁ Qout) :
    Admissible (B₁,R) := by
  have l := p.step w₁
  refine ⟨?_,u.sound,p.sound,(p.rate.trans u.rate.symm).le,l.rate.trans u.rate.symm,stored_le _⟩
  change rem (Vault.step (pre (B₁,R)),R) < rem (B₁,R)
  rw [l.left,u.left]
  have := l.cur.during.time
  have := u.cur.during.time
  have := w₁.pos
  omega

end March
end NR15.Radius
