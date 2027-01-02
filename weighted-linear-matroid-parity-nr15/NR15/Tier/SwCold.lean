import NR15.Tier.SwPerm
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

variable {h : During τ y π init H₀ o b s A z P₀ G t}

open Stages
variable {S : Finset (Fin n)} {Q : Fin n → ℤ}


structure Cold (S : Finset (Fin n)) (s : Fin n) (P : Fin n → ℤ)
    (A : Hubs B H) (z : Cabinet F) (G : Matrix (Fin n) (Fin n) F) : Prop where
  sub : ∀ i, A.ofAxis s = A.ofAxis i → i ∈ S
  hold : (∀ i ∈ S, A.ofAxis s = A.ofAxis i) → 2 ≤ S.card →
    Internal (fun i => i ∈ S) G ∧
    ∑ i ∈ S, P i ≤ ∑ i ∈ S, evalAt n z.1.1.1.2 i

theorem Cold.start (a : ∀ i, A.ofAxis s = A.ofAxis i → i ∈ S)
    (u : IsUnit G) (z₀ : Internal (fun i => i ∈ S) G)
    (h : Repair.Carries P q₀ G) : Cold S s P A z G :=
  ⟨a,fun _ _ => ⟨z₀,carries_sum u z₀ h⟩⟩

theorem Cold.step (a : Cold S s P A z G) (w : Look A z P₀)
    (l : w.guide.stage.level s ≠ 2) :
    Cold S s P w.peel.hubs (hopBack z) (TickMatrix w*G) := by
  refine ⟨fun i e => a.sub i (next_eq w l e),?_⟩
  intro g t
  have b (i) (u : i ∈ S) := next_eq w l (g i u)
  obtain ⟨u,v⟩ := a.hold b t
  refine ⟨Internal.comp ?_ u,v.trans (cold_sum w l t b)⟩
  have e : (fun i => i ∈ S) = fun i => A.ofAxis s = A.ofAxis i :=
    funext fun i => propext ⟨b i,a.sub i⟩
  rw [e]
  exact tick_local w l

end NR15.Radius
