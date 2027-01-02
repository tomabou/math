import NR15.Tier.IfLight
import NR15.Tier.SrLand
import NR15.Flag.CentreLevel
import NR15.Tier.XbWalk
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
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Light
variable {gate : Set (Fin n) → Bool → Prop}


variable {out : Cabinet F}
local notation "flat" => rowBits n (Refill.File.rows y)

set_option maxHeartbeats 750000 in
theorem light_walk (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀) (m : o+b ≤ y.count)
    (u : Balanced (flat) gate) (i : Fin n)
    (walk : Front.Walk A z P₀ out)
    (h : During τ y π init H₀ o b s A z P₀ G t) (f : Preserves G (flat) (Repair.shade n z)) :
    Light.amountAt out (flat) gate i ≤ Light.amountAt z (flat) gate i +
      min (leftTime z) (credit y.tape (flat) gate i o b) := by
  induction walk generalizing G t with
  | stop _ _ => exact Nat.le_add_right _ _
  | @step U H _ B A z y₁ P₀ w _ ih =>
    have next := ih (h.step w) (tick_side w f)
    rw [Look.spent] at next
    by_cases l : Light.amountAt z (flat) gate i < Light.amountAt (hopBack z) (flat) gate i
    · have q := front h a c m u w (misses h f w i) l
      have r := lamp h w gate i
      have k := w.le
      omega
    omega


open NR15.Small.Screen NR15.Small.Screen.Dual

set_option maxHeartbeats 1000000 in
theorem light_conclude (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀) (m : o+b ≤ y.count)
    (h : Segment r₀ (rowBits n y.rows) o b s)
    (l : Laid τ r₀ o b s y.rows (rowBits n y.rows) κ π' p' G z)
    (v : Window P₀₀ p' G Δ)
    (u : Balanced (flat) gate) (i : Fin n) :
    Light.amountAt (conclude z) (flat) gate i ≤ Light.amountAt z (flat) gate i +
      credit y.tape (flat) gate i o b := by
  obtain ⟨_,_,_,_,_,A,P₀,M,b₁,q,k,side⟩ := l.ready
  unfold Laid at l
  rw [← l.run.price] at v
  have g : During τ y π init H₀ o b s A z P₀ G 0 := by
    refine ⟨b₁.ready,h,b₁.frame,?_,⟨M,q,k⟩,reb_start v,?_,le_rfl⟩
    · refine ⟨?_,l.init.depth,l.shade,fun i _ => l.init.toll i⟩
      rw [(Phys.printed b₁.ready.root.data).1,(Phys.printed b₁.ready.root.data).2]
      exact ⟨_,q.chart⟩
    rw [l.limit,zero_add,Route.limit_eq]
  exact (light_walk a c m u i (Front.walk b₁.ready) g side).trans
    (Nat.add_le_add_left (min_le_right _ _) _)
end March
end NR15.Radius

