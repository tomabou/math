import NR15.Flag.MarbleNode
import NR15.Flag.EntryPair
import NR15.Flag.BrineArrived
/-! Each fresh white arm reads two physical rows from the
entering part of the physical surface. -/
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


include r calendar grows plan filled in
theorem obtains {j : ℕ} (l : j < Batch.width z₀) :
    ∃ i ∈ area₀, ∃ k ∈ area₀, (new₀ j).2.1 = i.val ∧ (new₀ j).2.2 = k.val := by
  have e : j/2 < I.1 := by rw [Batch.width,filled.amount] at l; omega
  obtain ⟨i,v,p⟩ := plan.hit ⟨j/2,e⟩
  obtain ⟨k,y,_,h⟩ := r.peer i
  obtain ⟨b₁,b₂⟩ := mem_sdiff.mp v.1
  have top := Fold.in_body.mp b₁
  have low : i ∉ Level.cell x bot₀ hub₀ := mt Fold.in_core.mpr b₂
  have a₀ := Fold.depth r.sound a
  have t := Bottom.paired_cell r calendar grows (Fold.wide le_rfl a₀) h top
  have z : k ∉ Level.cell x bot₀ hub₀ :=
    fun p => low (Bottom.paired_cell r calendar grows (Fold.wide a₀ le_rfl) h.symm p)
  refine ⟨i,⟨top,low⟩,k,⟨t,z⟩,?_⟩
  have f : new₀ j = Batch.code (Batch.bundle z₀) j := tab_in _ _ l
  rw [f]
  change (Batch.row z₀ (j/2)).2.1.1 = _ ∧ (Batch.row z₀ (j/2)).2.1.2.1 = _
  rw [(filled.data ⟨j/2,e⟩ i p).1]
  exact ⟨rfl,y⟩

theorem stays_on {c : Bool} :
    Crossing.support before₀ c ⊆ Crossing.support after₀ c := by
  intro i t
  obtain ⟨j,m⟩ := mem_pool.mp t
  exact mem_pool.mpr ⟨_,Fringe.post (y:=fringe₀) m⟩

end Flood
end NR15.Flag.Ordered

