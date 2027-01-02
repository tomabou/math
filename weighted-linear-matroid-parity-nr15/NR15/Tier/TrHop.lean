import NR15.Tier.TrWing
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


theorem Wing.next (u : wing A z P₀ N e) (w : Look A z P₀)
    (k : Limit origin c₀ d₀ t₀ cap) (c : Desk.Chart n cards pairs cap V.2) (l : e < fee) :
    wing w.peel.hubs (hopBack z) w.peel.parts (TickMatrix w*N) (e+long) ∧
    e+long ≤ fee := by
  obtain ⟨f,j⟩ := u.state.flight.sweep.before c.choice (u.fit w).ready l (u.rest w).1
  have y := u.current.after u.state.flight.sweep.ground f
  have q := u.state.next f y (u.rest w).1 c.dates j
  have r := u.current.next w
  rw [← Matrix.mul_assoc] at r
  have l₀ : t₀+((e+long:ℕ):ℤ) = (now)+(long:ℤ) := by omega
  rw [← l₀] at r
  rw [twist_eq] at q
  change Queue _ _ _ _ _ (transport (TickMatrix w) (transport (N*G) (K₀))) _ _ _ _ _ _ _ _ at q
  rw [transport_comp,← Matrix.mul_assoc] at q
  have p := (u.live w).post.trans ((u.turn w).symm.trans f.pin)
  refine ⟨⟨r,?_,p,u.time.next,tick_side w u.sides,q⟩,j⟩
  rw [l₀]
  exact (u.live w).next (u.guard k (j.trans_lt c.choice.early))

theorem Wing.endgame (u : wing A z P₀ N e) (w : Look A z P₀)
    (k : Limit origin c₀ d₀ t₀ cap) (c : Desk.Chart n cards pairs cap V.2) (l : e = fee) :
    w.guide.point h ≠ h ∨ cap ≤ e+long := by
  have p := u.fit w
  by_cases r : w.guide.point h = h
  · have a := u.current.during
    have b := a.leg.formation.joined
    have c₁ : Choice cards cap e := l.symm ▸ c.choice
    apply u.state.flight.sweep.finish c₁ p.ready _ (u.rest w).1
      (k.le.trans_eq (u.rest w).2)
    exact fun q => p.clear r a.frame b.separated b.initial (u.guard k q)
  exact .inl r

end March
end NR15.Radius
