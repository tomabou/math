import NR15.Tier.SwComplete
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

structure During (τ : Reprice.Task X n) (y : Refill.File F) (π init : Fin n → ℤ)
    (H₀ : Form F (Fin n → F)) (o b : ℕ) (s : Fin n)
    (A : Hubs B H) (z : Cabinet F) (P₀ : H → FamilyOut F (Fin n))
    (G : Matrix (Fin n) (Fin n) F) (t : ℤ) : Prop where
  state : Stacked A z P₀
  leg : Segment (Old.replay τ y H₀) (rowBits n y.rows) o b s
  frame : Frame (Route.delay (Old.replay τ y H₀) o b) (Route.price (Old.replay τ y H₀) o) (Route.price (Old.replay τ y H₀) o s) (adjusted s (Route.delay (Old.replay τ y H₀) o b) (onChildren (Route.owner (Old.replay τ y H₀) (o+b)) (Route.contact (Old.replay τ y H₀) o)) (Route.columns (Old.replay τ y H₀) o b)) (center s (Route.columns (Old.replay τ y H₀) o b)) A z t G
  past : Phys.History τ (Uncut.change (adjusted s (Route.delay (Old.replay τ y H₀) o b) (onChildren (Route.owner (Old.replay τ y H₀) (o+b)) (Route.contact (Old.replay τ y H₀) o)) (Route.columns (Old.replay τ y H₀) o b)) (Route.basis (Old.replay τ y H₀) o)) (tones n y.rows) z univ
  basis : ∃ M, Uncut (Uncut.change (adjusted s (Route.delay (Old.replay τ y H₀) o b) (onChildren (Route.owner (Old.replay τ y H₀) (o+b)) (Route.contact (Old.replay τ y H₀) o)) (Route.columns (Old.replay τ y H₀) o b)) (Route.basis (Old.replay τ y H₀) o)) (Recording.label τ) (piles n z) (Wedge.home A) B.B
    (Repair.transport G (adjusted s (Route.delay (Old.replay τ y H₀) o b) (onChildren (Route.owner (Old.replay τ y H₀) (o+b)) (Route.contact (Old.replay τ y H₀) o)) (Route.columns (Old.replay τ y H₀) o b))) M ∧ Pulls G M (((Old.replay τ y H₀)).basis o)
  backward : Rebound (Route.price (Old.replay τ y H₀) o) (evalAt n z.1.1.1.2) (Route.delay (Old.replay τ y H₀) o b) t (slack y.rows π init) G
  time : t + leftTime z = (Route.now (Old.replay τ y H₀) o b)
  nonneg : 0 ≤ t

theorem During.step (h : During τ y π init H₀ o b s A z P₀ G t) (w : Look A z P₀) :
    During τ y π init H₀ o b s w.peel.hubs (hopBack z) w.peel.parts
      (TickMatrix w*G) (t+elapsed z) := by
  have g := h.leg.formation.joined
  refine ⟨w.next,h.leg,h.frame.step g.separated g.initial w,h.past.hop w,?_,
    reb_step h.frame h.backward h.nonneg g.separated g.initial w,?_,by have := h.nonneg;omega⟩
  · obtain ⟨M,uncut,c⟩ := h.basis
    obtain ⟨N,q',u'⟩ := event w uncut
    rw [transport_comp] at q'
    exact ⟨N,q',u'.comp c⟩
  rw [Look.spent]
  have := h.time;have := w.le;omega

end NR15.Radius
