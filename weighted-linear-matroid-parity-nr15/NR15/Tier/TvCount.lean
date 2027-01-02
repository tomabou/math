import NR15.Tier.TvFlux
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


def extra (w : Look A z P₀) (s : Fin n) (d : Fin n → ℤ) (t : ℤ) :=
  if ripe d t then (shade n z (Wedge.home A s)).toNat else 2 + points w (released d t)

def cost (w : Look A z P₀) (s : Fin n) (d : Fin n → ℤ) (t : ℤ) (D : Finset ℤ) :=
  121 * due D t + extra w s d t

theorem Current.extra_le (u : stage₀) (w : Look A z P₀) : extra w s d₀ t ≤ 120 := by
  unfold extra
  split
  · generalize shade n z (Wedge.home A s) = c;cases c <;> decide
  next a =>
    have y := u.small w (le_of_not_gt a)
    omega

theorem Current.initial (u : stage₀) (w : Look A z P₀) :
    cost w s d₀ t reservations ≤
      600 * ((deposits d₀ c₀).card+2)*(3*(Δ).toNat+1) := by
  have b : (reservations).card ≤ ((deposits d₀ c₀).card+2)*(3*(Δ).toNat+1)+1 := bill_count _ _ _ _
  have p := due_bound reservations t
  have l := u.extra_le w
  have e : 2 ≤ ((deposits d₀ c₀).card+2)*(3*(Δ).toNat+1) :=
    (show 2 ≤ (deposits d₀ c₀).card+2 by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  unfold cost
  rw [Nat.mul_assoc]
  omega

theorem Current.slow (v : Valid τ y π init H₀ o b)
    (u : stage₀) (c : reserve) (a : ¬Active w s d₀ t)
    (w' : Look w.peel.hubs (hopBack z) w.peel.parts) :
    cost w' s d₀ (t+long) reservations < cost w s d₀ t reservations := by
  have f := u.next w
  have p := w.pos
  have e := due_anti reservations (show t < t+(long:ℤ) by omega).le
  unfold cost
  by_cases r : ripe d₀ t
  · have j : t ∈ reservations := by_contra fun m => a (u.active v r m c)
    have h := due_now (show t < t+(long:ℤ) by omega) j
    have y := f.extra_le w'
    omega
  have y : extra w' s d₀ (t+long) < extra w s d₀ t := by
    rw [extra,extra,ite_eq_right r]
    by_cases g : ripe d₀ (t+long)
    · rw [ite_eq_left g]
      generalize shade n (hopBack z) (Wedge.home w.peel.hubs s) = u₀₁
      cases u₀₁ <;> simp [Bool.toNat] <;> omega
    rw [ite_eq_right g]
    have eq : released d₀ t = released d₀ (t+long) :=
      eq_of_subset_of_card_le (released_mono d₀ (by omega))
        ((le_of_not_gt g).trans u.size)
    have z := f.still w'
    rw [← eq] at z ⊢
    exact Nat.add_lt_add_left ((u.still w).strict z (le_of_not_gt r)) _
  omega

theorem follow (c : reserve) (w' : Look w.peel.hubs (hopBack z) w.peel.parts) :
    Hold w' (block r₀ o s) s P₀₀ (TickMatrix w*G) := by
  intro e
  have l := mt (w.grows w' s) e
  exact (c l).step w l

end March
end NR15.Radius
