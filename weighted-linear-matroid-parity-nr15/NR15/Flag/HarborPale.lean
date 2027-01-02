import NR15.Flag.HarborApart
import NR15.Flag.HearthSend
import NR15.Flag.ChamberPale
import NR15.Flag.BrineActive
import NR15.Flag.BrineBound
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

open NR15.Flag.Numerical
variable {M₀ : Mem ℕ} {n j₁ K₀ J₀ l₁ k₀ : ℕ}
    {G L : Grid F} {Φ : ℕ → Dual F (Fin N → F)}
    {σ : ℕ} {A₀ : TagTree.Array}
    (ws : Physical x s (Fold.bot a) (Fold.hub r.sound a) W)
    (v : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ X)
    (old : Bundle.Resides d₀ P₁ Fin.val A₀ n k₀)
    (cell : AtCell x Y s (Fold.bot a) (Fold.hub r.sound a) d₀)
    (paint : Paint x s)
    (gap : Fold.top a < Fold.bot a)
    (keys : ∀ i : Fin N, M₀ i.val = Zone.physical K₀ i.val)
    (actual : Torch.Actual r.sound E₀ Φ)
    (leaves : ∀ i < m, TagTree.Valid A₀ n i {i} 2)
    (low : Zone.openAt K₀ (Zone.base K₀ σ (Ridge.rank r.sound a)) ≤ n)
    (high : n ≤ Zone.openAt K₀ (Zone.base K₀ σ (Ridge.rank r.sound a)) + K₀)
    (live : Crossing.support P₁ false ⊆ Zone.arms K₀ (Ridge.rank r.sound a))
local notation "rk₀" => (Ridge.rank (Profile.sound r) a)
local notation "pos₀" => (Zone.base K₀ σ rk₀)
local notation "pin₀" => (Zone.mark K₀ pos₀ + 1)
local notation "uid₀" => (fun i : Fin N => M₀ i.val)
local notation "test₀" => (Torch.code (Fin.val a) true)
local notation "read₀" => (L test₀)
local notation "page₀" => (Torch.paper M a I true)
local notation "ticket₀" => ((Slip.clear M,a.val,I) : Slip.Ticket F)
local notation "request₀" =>
  (((ticket₀,(P₁,pin₀),(fun _ _ => 0),n,A₀),M₀,G,read₀) : Brine.Request F)
local notation "batch₀" => (Slip.draft (Brine.job request₀))
local notation "left₀" => (den (Profile.sound r) a W d₀ X batch₀ t₀ n)
local notation "status₀" => (Chamber.content x E₀ s uid₀ left₀)
local notation "sent₀" => (Chamber.emits x E₀ s uid₀ (Profile.sound r) Φ a false L left₀)
local notation "scope₀" => (Fold.Body (Profile.sound r) a \ Fold.Core (Profile.sound r) a)
local notation "order₀" => ((request₀,page₀,t₀) : Brine.Order F)
local notation "event₀" => (Brine.entry order₀)

def fringeRows (x : Cabinet F) (p : Level.Sound N x) (a : Fold.Slot x)
    (s : Fin N → ℤ) (E : Pullback F N) (ξ : Mem ℕ) : Mix.Reg F N :=
  fun c i v => ∃ j ∈ Fold.Body p a \ Fold.Core p a,
    ξ j.val = i ∧ Beam.want s c j ∧ E (Fold.gate p a j) (axis F j) = v
local notation "zone₀" => (fringeRows x (Profile.sound r) a s E₀ M₀)

include r ws v old cell in
theorem den_old : Chamber.Live x Y s left₀ := ⟨cell,ws,v,old.toStores,old.bound⟩

include r actual h₀ v old cell ws in
theorem prices (emit : sent₀) (i : Fin d₀.n) :
    read₀ (Bundle.name P₁ i.val) = probe x top₀ bot₀ hub₀ (X i) :=
  (emit.arm (den_old r ws v old cell) i).next.read.trans
    (descend_row (Travel.body r.sound.own r.sums h₀.walk (Fold.bottom r.sound a))
      (trajectory r.sound.own r.sums h₀.walk v i) (actual a true))

include r in
theorem den_heard
    (emit : sent₀)
    (side : ∀ i v, zone₀ false i v → Torch.Hears r.sound Φ a true L i v)
    (i v) (h : Station.direct s uid₀ (expandAt r.sound a E₀ W t₀)
      (Chamber.node x E₀ left₀) false i v) :
    Torch.Hears r.sound Φ a true L i v := by
  rcases h with ⟨j,u,rfl,d,rfl⟩|t
  · change Torch.Hears _ _ _ _ _ _ (E₀ (entry r.sound a j) (startAt r.sound a W j))
    by_cases m : j ∈ Fold.Core r.sound a
    · rw [main_gate m,entry_core m]
      exact (emit.row (Fold.in_core.mp m)).next
    have y := mem_sdiff.mpr ⟨Fold.in_body.mpr u,m⟩
    rw [side_gate y,entry_side y]
    exact side _ _ ⟨j,y,rfl,d,rfl⟩
  exact (emit _ _ (.inr t)).next

include r old live in
theorem safe_pin :
    ∀ i : Fin d₀.n, Bundle.name P₁ i.val < n →
      Bundle.name P₁ i.val ≠ pin₀ := by
  intro i h e
  have w := Zone.pin (N:=K₀) (t:=σ) (l:=rk₀) (k:=rk₀) (by decide : 1 < 2)
  exact w (e ▸ live (Bundle.mem_pool.mpr ⟨_,i.isLt.trans_eq old.len.symm,Or.inl rfl,rfl⟩))

end Flood
end NR15.Flag.Ordered
