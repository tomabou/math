import NR15.Tier.TvCount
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


theorem Current.flip (u : stage₀) (a : Active w s d₀ t)
    (l : w.guide.point s ≠ post) :
    shade n z post = true ∧ shade n (hopBack z) (Wedge.home w.peel.hubs s) = false := by
  have g := u.fit a
  have v := w.retain u.neat _ g.hot g.big g.inGroup
  have x : w.guide.stage.pin post = w.guide.point s :=
    (ite_eq_left g.core.live).trans
      (congrArg w.guide.pin (show A.ofAxis post = A.ofAxis s from A.own _))
  rw [g.head,x] at v
  rw [a.post]
  exact v.resolve_left l.symm

theorem Limit.next_bill (u : stage₀) (l : Limit z c₀ d₀ t cap)
    (f : t+cap ≤ t₀) : due reservations t₀ < due reservations t := by
  have e : t < t+cap := by have := l.pos;omega
  apply due_later e f
  rcases l.exact with r|⟨i,h,q⟩
  · rw [r,u.during.time]
    exact mem_insert_self _ _
  refine has_bill (d₀ i) (.inr (.inr ?_)) q.le ?_
  · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩,rfl⟩
  have := slack_nonneg y.rows π init;omega

theorem Current.fast {U₁ H₁ : Type} [Fintype U₁] {B₂ : Family F (Fin n) U₁}
    {A₁ : Hubs B₂ H₁} {z₁ : Cabinet F} {Qout : H₁ → FamilyOut F (Fin n)}
    {w₁ : Look A₁ z₁ Qout} {G₁ : Matrix (Fin n) (Fin n) F}
    (u : stage₀) (a : Active w s d₀ t) (l : Limit z c₀ d₀ t cap)
    (v : Current τ y π init H₀ o b s A₁ z₁ Qout G₁ (t+e))
    (d : Active w₁ s d₀ (t+e)) (h : Wedge.home A₁ s = post)
    (exit₀ : w₁.guide.point s ≠ post ∨ cap ≤ e+elapsed z₁)
    (w' : Look w₁.peel.hubs (hopBack z₁) w₁.peel.parts) :
    cost w' s d₀ (t+e+elapsed z₁) reservations < cost w s d₀ t reservations := by
  have b := v.next w₁
  have lt : t < t+e+elapsed z₁ := by have := w₁.pos;omega
  have r : ripe d₀ t := lt_of_not_ge (fun m => u.no_active m w a)
  have r' : ripe d₀ (t+e+elapsed z₁) :=
    lt_of_lt_of_le r (card_le_card (released_mono _ lt.le))
  unfold cost extra
  rw [ite_eq_left r,ite_eq_left r']
  rcases exit₀ with y|y
  · obtain ⟨x,z⟩ := v.flip d (by rw [h]; exact y)
    rw [h,v.shade_eq,← u.shade_eq] at x
    rw [x,z]
    have := due_anti reservations lt.le
    simp only [Bool.toNat_true,Bool.toNat_false];omega
  have p := l.next_bill u (show t+cap ≤ t+e+elapsed z₁ by omega)
  have q : (shade n (hopBack z₁) (Wedge.home w₁.peel.hubs s)).toNat ≤ 1 := by
    generalize shade n (hopBack z₁) _ = zz;cases zz <;> decide
  omega

end March
end NR15.Radius
