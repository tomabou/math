import NR15.Flag.ChamberMarble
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


variable (lo : ∀ i : Fin d₀.n, name (Batch.handle z₀).1 i.val < n)
    (high : ∀ i : Fin D₀.n, name (Batch.run z₀).1.1 i.val < Batch.base z₀ + Batch.width z₀)
    (lim : n ≤ Batch.base z₀)
    (done : Under x (Fold.top a) (Fold.hub r.sound a) s D₀ (fore r.sound a W X bill))


local notation "start₀" => (den (Profile.sound r) a W d₀ X z₀ t₀ n)
local notation "finish₀" => (roof (Profile.sound r) a W X bill t₁)
variable (cell : AtCell x Y s (Fold.bot a) (Fold.hub (Profile.sound r) a) d₀)
    (trail : Roll M x A τ f pay s Y (Fold.hub (Profile.sound r) a) (Fold.bot a) d₀ (Fold.top a) D₀)
    {J₀ K₀ σ : ℕ}
local notation "rank₀" => (Ridge.rank (Profile.sound r) a)
local notation "from₀" => (Zone.openAt K₀ (Zone.base K₀ σ rank₀))
variable (gap : (Fold.top a) < (Fold.bot a))
    (g₁ : t₁ = t₀ + ((wageOn N x (Fold.top a) (Fold.hub (Profile.sound r) a)) - (wageOn N x (Fold.bot a) (Fold.hub (Profile.sound r) a))))
    (pin : e.2.2.1 = Zone.mark K₀ (Zone.base K₀ σ (Ridge.rank (Profile.sound r) a))+1)
    (low : (Zone.openAt K₀ (Zone.base K₀ σ (Ridge.rank (Profile.sound r) a))) ≤ n)
    (short : (Batch.base z₀+Batch.width z₀) ≤ (Zone.openAt K₀ (Zone.base K₀ σ (Ridge.rank (Profile.sound r) a))) + 2*K₀)
    (live : Crossing.support (Prod.fst (Batch.handle z₀)) false ⊆ Zone.arms K₀ (Ridge.rank (Profile.sound r) a))
    (scale : 2 ≤ J₀)
    (phase : Beam.Phase uid ((paleStroke (Profile.sound r) a E₀ W t₀ e z₀ M₀)).start ((atNode x E₀ (Fold.top a) (Fold.hub (Profile.sound r) a) (boost (Profile.sound r) a W) t₁ D₀ (fore (Profile.sound r) a W X bill) (Prod.fst (Prod.fst (Batch.run z₀))) (Batch.base z₀+Batch.width z₀))).chart e (Fold.hub (Profile.sound r) a))
open Station.Menu

include h₀ r calendar grows plan filled ws v bill pre post correct keys trigger lo high lim done
include cell trail gap g₁ pin low short live scale phase
theorem stage {l₀ : ℕ} :
    Chamber.Stage s uid E₀ Y τ f r.sound a K₀ J₀ l₀ start₀ finish₀
      event₀ (white (offer z₀ M₀ e)) := by
  have w := pale_step h₀ r calendar grows plan filled ws v bill pre post correct
    keys trigger lo high lim done phase
  exact ⟨w,protected_pale r pin w live low lim rfl short rfl,live,
    offered r calendar grows plan filled,costed r plan filled scale,Nat.zero_le _,
    den_live r ws v pre lo cell,roof_live h₀ r ws bill post high done cell trail,
    roof_safe h₀ r bill pre post trigger trail gap g₁,fun _ => Fold.in_body.mpr⟩

end Flood
end NR15.Flag.Ordered
