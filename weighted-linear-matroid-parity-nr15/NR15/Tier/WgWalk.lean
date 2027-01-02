import NR15.Tier.WgFine
import NR15.Tier.WgUnique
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


variable {out : Cabinet F}
theorem exact_walk (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀) (m : o+b ≤ y.count)
    (walk : Front.Walk A z P₀ out)
    (h : During τ y π init H₀ o b s A z P₀ G t)
    (back : Rebound (fine) q₀ d₀ t 0 G)
    (f : Footprint false (record out) γ (Recording.label τ) π' p' σ' J₀ K M)
    (u : Pulls D M ((r₀).basis o)) :
    Exact new π init P₁ (evalAt n out.1.1.1.2) (exiting D s u₀) := by
  induction walk generalizing G t with
  | stop _ t₀ =>
    obtain ⟨N,v,z⟩ := h.basis
    obtain ⟨_,q,_⟩ := verify h.state (Phys.Reader.binary τ) v h.past.depth
    have y := same_matrix q f z u
    subst D
    have e := h.time
    rw [t₀,Nat.cast_zero,add_zero] at e
    subst t
    have g := h.leg.formation.joined
    have r := (h.frame.route.control g.separated g.initial).2
    exact exact_end a c h.leg m q z (fun i => h.past.fee i (mem_univ _))
      (r.mul (change_unit g.zero)) (h.frame.above h.state) back
  | step w l ih =>
    have g := h.leg.formation.joined
    exact ih (h.step w) (sharp_reb_step h.frame back h.nonneg g.separated g.initial w) f

end NR15.Radius
