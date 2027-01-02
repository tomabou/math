import NR15.Flag.MarbleFresh
import NR15.Flag.RibbonLaw
/-! Pale strokes move every old arm and introduce exactly the
unmasked pair rows. There are no external arms on a pale stroke. -/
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


def writes (M : Mem ℕ) (e : Sluice.Entry F) (z : Batch.Input F)
    (i : ℕ) (item : Lace.Item F) (a b : Fin N) (l r : F) :=
  ∃ j < Batch.width z, let w := (Batch.run z).2 j; 
    Batch.base z+j = i ∧ item = Lace.pair M e w ∧ w.2.1 = a.val ∧ w.2.2 = b.val ∧
    w.1.1 = l ∧ w.1.2 = r

def paleStroke (b : Level.Sound N x) (a : Fold.Slot x)
    (E : Pullback F N) (W : Fin N → Fin N → F) (t : ℤ)
    (e : Sluice.Entry F) (z : Batch.Input F) (M : Mem ℕ) : Station.Stroke F N where
  entry := e
  start := expandAt b a E W t
  pivot := Fold.hub b a
  effort := fun c => 1+Fringe.additions (Batch.install (Batch.bundle z)) c
  active := Crossing.support (Batch.handle z).1
  side := fun _ _ _ => False
  links := fun _ _ => False
  pair := writes M e z
  demand := 0

local notation "event₀" => (paleStroke (Profile.sound r) a E₀ W t₀ e z₀ M₀)

include r calendar grows plan filled keys in
theorem paired_stroke {i : ℕ} {item : Lace.Item F} {a₁ b₁ : Fin N} {l r₁ : F}
    (c : (event₀).pair i item a₁ b₁ l r₁) :
    a₁ ∈ area₀ ∧ b₁ ∈ area₀ ∧ ∃ (f : Mem ℕ) (w : Batch.Fix F),
      item = Lace.pair f e w ∧ f w.2.1 = uid a₁ ∧ f w.2.2 = uid b₁ ∧
      w.1.1 = l ∧ w.1.2 = r₁ := by
  obtain ⟨j,h,_,p,a₂,b₂,g,y⟩ := c
  obtain ⟨a₀,l₀,b₀,u,d₁,d₂⟩ := obtains r calendar grows plan filled h
  have f : a₀ = a₁ := Fin.ext (d₁.symm.trans a₂)
  have t : b₀ = b₁ := Fin.ext (d₂.symm.trans b₂)
  exact ⟨f ▸ l₀,t ▸ u,M₀,new₀ j,p,(congrArg M₀ a₂).trans (keys _),
    (congrArg M₀ b₂).trans (keys _),g,y⟩

end Flood
end NR15.Flag.Ordered

