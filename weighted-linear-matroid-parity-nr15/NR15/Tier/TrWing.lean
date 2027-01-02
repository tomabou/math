import NR15.Tier.TrCourse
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


structure Wing (τ : Reprice.Task X n) (y : Refill.File F) (π init : Fin n → ℤ)
    (H₀ : Form F (Fin n → F)) (o b : ℕ) (s : Fin n)
    (origin : Cabinet F) (t₀ : ℤ) (h : Fin n)
    (G : Matrix (Fin n) (Fin n) F) (V : Desk.Work F)
    (cards : Fin n → Agenda F) (pairs : Fin n → Fin n × Fin n)
    (σ : Option (Fin n × Fin n))
    (A : Hubs B H) (z : Cabinet F) (P₀ : H → FamilyOut F (Fin n))
    (N : Matrix (Fin n) (Fin n) F) (e : ℕ) : Prop where
  current : Current τ y π init H₀ o b s A z P₀ (N*G) (t₀+e)
  live : ∀ w : Look A z P₀, Active w s (Route.delay (Old.replay τ y H₀) o b) (t₀+e)
  home : Wedge.home A s = h
  time : Desk.Timed origin z e
  sides : Preserves N (shade n origin) (shade n z)
  state : Queue origin A z (shade n z) h
    (transport (N*G) (adjusted s (Route.delay (Old.replay τ y H₀) o b)
      (onChildren (Route.owner (Old.replay τ y H₀) (o+b)) (Route.contact (Old.replay τ y H₀) o))
      (Route.columns (Old.replay τ y H₀) o b)))
    σ (leftTime origin+1) e cards pairs N (Desk.Clock.count (Desk.times V)) (Desk.times V).2

local notation "wing" => Wing τ y π init H₀ o b s origin t₀ h G V cards pairs σ

theorem Wing.fit (u : wing A z P₀ N e) (w : Look A z P₀) :
    Fit w h (pending A d₀ (now)) :=
  u.home ▸ u.current.fit (u.live w)

theorem Wing.turn (u : wing A z P₀ N e) (w : Look A z P₀) :
    w.guide.point h = w.guide.point s :=
  congrArg w.guide.pin ((congrArg A.ofAxis u.home.symm).trans (A.own _))

theorem Wing.guard (u : wing A z P₀ N e) (k : Limit origin c₀ d₀ t₀ cap)
    (l : e+long < cap) (i : Fin n) (b : shade n z i = true) (a : (now) < d₀ i) :
    (now)+(long:ℤ) < d₀ i := by
  rw [u.current.shade_eq] at b
  have := k.first _ b (by omega)
  omega

theorem Wing.rest (u : wing A z P₀ N e) (w : Look A z P₀) :
    e+long < bo ∧ left = e+leftTime z := by
  have := u.time.left
  have := w.le
  have := w.pos
  omega

end March
end NR15.Radius
