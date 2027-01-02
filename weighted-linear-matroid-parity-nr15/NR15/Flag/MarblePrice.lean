import NR15.Flag.CanvasFit
import NR15.Flag.MarbleOffer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)


namespace Flood
open NR15.Flag.Aux TF Bundle
variable {E₀ : Pullback F N} {uid : Fin N → ℕ} {e : Sluice.Entry F}
    {t₀ t₁ : ℤ}
    {a₀ : Alt A} (h₀ : Tide x A τ f pay s Y a₀ E₀ 0) (v₀ : Level.Sound N x)
    {d₀ D₀ : Ledger F N (Fin m)} {X : Fin d₀.n → Fin N → F}
    {P₁ : Bundle.Packet} {b l : ℕ}

open Pale
variable {z₀ : Batch.Input F} {src : ℕ → Fin m}
    {I : Ids} (r : Profile M x τ f)
    (calendar : Begins x A τ f pay s Y 0)
    (grows : Growing N x 0)
    (plan : Layout r.sound a I)
    (filled : Filled M r.sound a I z₀ src)
local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub (Profile.sound r) a)
local notation "area₀" => (Level.cell x top₀ hub₀ \ Level.cell x bot₀ hub₀)
local notation "before₀" => (Prod.fst (Batch.handle z₀))
local notation "after₀" => (Prod.fst (Prod.fst (Batch.run z₀)))
local notation "new₀" => (Prod.snd (Batch.run z₀))
local notation "fringe₀" => (Batch.install (Batch.bundle z₀))

variable {M₀ : Mem ℕ} {n j₀ : ℕ} {trial : Mem F}
    (ws : Physical x s (Fold.bot a) (Fold.hub r.sound a) W)
    (v : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ X)
    (bill : Batch.Shape d₀ D₀ z₀ src)
    (pre : Bundle.Stores d₀ (Batch.handle z₀).1)
    (post : Bundle.Stores D₀ (Batch.run z₀).1.1)
    (correct : ∀ i : Fin d₀.n, trial i.val =
      debit x (Fold.top a) (Fold.bot a) (Fold.hub r.sound a) (d₀.price i) (X i))
    (keys : ∀ i : Fin N, M₀ i.val = uid i)
local notation "mint₀" => (Batch.base z₀+Batch.width z₀)
local notation "dest₀" => (fore (Profile.sound r) a W X bill)
local notation "cost₀" => (wageOn N x bot₀ hub₀)
local notation "cost₁" => (wageOn N x top₀ hub₀)
local notation "bill₀" => (Pale.trigger (before₀,j₀,trial,cost₀,cap x top₀ bot₀ hub₀) t₀)
local notation "at₀" => (atNode x E₀ bot₀ hub₀ W t₀ d₀ X before₀ n)
local notation "at₁" =>
  (atNode x E₀ top₀ hub₀ (boost (Profile.sound r) a W) t₁ D₀ dest₀ after₀ mint₀)

local notation "event₀" => (paleStroke (Profile.sound r) a E₀ W t₀ e z₀ M₀)
variable (trigger : e.1 = Pale.trigger ((Batch.handle z₀).1,e.2.2.1,trial,
      wageOn N x (Fold.bot a) (Fold.hub r.sound a),
      cap x (Fold.top a) (Fold.bot a) (Fold.hub r.sound a)) t₀)

open NR15.Flag.Aux.Station.Menu
open NR15.Flag.Aux.Ridge (piece)
include r plan

theorem layout_small :
    I.1 ≤ #(Fold.Light r.sound a) := by
  choose i u h using plan.hit
  have g : Function.Injective i := by
    intro b c e
    exact plan.inj b c ((h b).trans ((congrArg Fin.val e).trans (h c).symm))
  have d : ∀ b, i b ∈ Fold.Light r.sound a := by
    intro b
    obtain ⟨p,n⟩ := mem_sdiff.mp (u b).1
    exact mem_filter.mpr ⟨p,fun _ m y => n (m.1.2 y)⟩
  rw [← Fintype.card_fin I.1,← card_univ]
  exact card_le_card_of_injOn i (fun k _ => d k) g.injOn

include filled
theorem possible (β γ : Bool) (J : ℕ) (h : 2 ≤ J) :
    (Station.Menu.select (white (offer z₀ M₀ e)) β false γ).1+1 ≤ J * piece r.sound a false := by
  refine (Nat.add_le_add_right (white_size _ _ _ _) _).trans
    (le_trans ?_ (Nat.mul_le_mul_right _ h))
  change Batch.width z₀+1 ≤ 2*(#(Fold.Light r.sound a)+2)
  rw [Batch.width,filled.amount]
  have := layout_small r plan
  omega

theorem costed {J : ℕ} (h : 2 ≤ J) :
    Cloth.Costed r.sound a J event₀ (white (offer z₀ M₀ e)) := by
  have y : 1 ≤ J * piece r.sound a true :=
    Nat.mul_pos (by omega) (Nat.succ_pos _)
  constructor
  · rintro (_|_)
    · refine le_trans ?_ (Nat.mul_le_mul_right _ h)
      change 1+Batch.width z₀ ≤ 2*(#(Fold.Light r.sound a)+2)
      rw [Batch.width,filled.amount]
      have := layout_small r plan
      omega
    exact y
  rintro β (_|_) γ
  · exact possible r plan filled β γ J h
  cases β <;> cases γ <;> exact y

end Flood
end NR15.Flag.Ordered

