import NR15.Flag.MarbleStroke
/-! A concrete pale stroke discharges the common local read
interface. No arm of the opposite side is inspected. -/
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


include r calendar grows plan filled bill
theorem pair_feed {i : Fin D₀.n} (l : i.val < Batch.width z₀)
    {G : Mem F} {φ : Dual F (Fin N → F)} {S : Set ℕ}
    (w : Station.Inputs s event₀ at₁ false false S φ G) :
    G (Batch.base z₀+i.val) = φ (E₀ top₀ (dest₀ i)) := by
  obtain ⟨i₀,_,i₁,_,p,q⟩ := obtains r calendar grows plan filled l
  rw [new_read bill l rfl p q]
  exact w.fresh rfl rfl _ (Lace.pair M₀ e (new₀ i.val)) i₀ i₁
    (new₀ i.val).1.1 (new₀ i.val).1.2 ⟨i.val,l,rfl,rfl,p,q,rfl,rfl⟩

include h₀ ws v pre post correct trigger
theorem pale_acts (d : Mem (Pulse.Event F)) (t : ℕ) (ev : d t = e.1)
    (c back : Bool) (S : Set ℕ) (l : ℕ) (f : (event₀).active c ⊆ S)
    (φ : Dual F (Fin N → F)) (G : Mem F)
    (w : Station.Inputs s event₀ at₁ c back S φ G) :
    Lace.Works d t l back c (at₀).list (at₁).list (φ ∘ (at₀).arms) (φ ∘ (at₁).arms)
      ((event₀).active c) S G := by
  have g := w.heard
  change G e.2.2.1 = φ (E₀ (entry r.sound a hub₀) (startAt r.sound a W hub₀)) at g
  rw [entry_core (Fold.bottom r.sound a),main_gate (Fold.bottom r.sound a)] at g
  refine white_load (φ:=φ) r.sound.own r.sums h₀.walk ws v bill pre post correct
    f w.pin g (ev.trans trigger) ?_
  rintro rfl rfl i k
  exact pair_feed r calendar grows plan filled bill k w

end Flood
end NR15.Flag.Ordered

