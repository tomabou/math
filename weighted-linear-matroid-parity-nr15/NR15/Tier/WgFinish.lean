import NR15.Tier.WgWalk
import NR15.Tier.SrLand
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

local notation "new" => Route.owner r₀ (o+b)
local notation "fine" => fun i => Route.price r₀ o i +
  (ite (Quiet (Route.owner r₀ o) π init i) 0 (slack y.rows π init))

open NR15.Small.Screen NR15.Small.Screen.Dual

set_option maxHeartbeats 1000000 in
theorem exact_conclude (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀) (m : o+b ≤ y.count)
    (h : Segment r₀ (rowBits n y.rows) o b s)
    (l : Laid τ r₀ o b s y.rows (rowBits n y.rows) κ π' p' G z)
    (v : Clearance τ r₀ o b s (rowBits n y.rows) z D)
    (r : Window P₀₀ p' G Δ)
    (w : Exact old π init P₀₀ p' G) :
    Exact new π init P₁ (evalAt n (conclude z).1.1.1.2) (exiting D s u₀) := by
  obtain ⟨_,s₁⟩ := v
  obtain ⟨_,_,_,_,_,_,_,d,_,e⟩ := s₁.reached
  obtain ⟨_,f,_⟩ := verify d (Phys.Reader.binary τ) e l.depth
  obtain ⟨_,_,_,_,_,A,P₀,M,b₁,q,k,_⟩ := l.ready
  unfold Laid at l
  rw [← l.run.price] at r w
  have g : During τ y π init H₀ o b s A z P₀ G 0 := by
    refine ⟨b₁.ready,h,b₁.frame,?_,⟨M,q,k⟩,reb_start r,?_,le_rfl⟩
    · refine ⟨?_,l.init.depth,l.shade,fun i _ => l.init.toll i⟩
      rw [(Phys.printed b₁.ready.root.data).1,(Phys.printed b₁.ready.root.data).2]
      exact ⟨_,q.chart⟩
    rw [l.limit,zero_add,Route.limit_eq]
  exact exact_walk a c m (Front.walk b₁.ready) g (exact_begin r w) f s₁.full

end NR15.Radius
