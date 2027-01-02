import NR15.Flag.PaleHop
/-! Every warm address on a pale screen is a fresh white pair,
and hence needs no preparation during a black pass. -/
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
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {Y : Publication F N L}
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
open Pale

local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub b₀ a)
local notation "base₀" => (Level.cell x bot₀ hub₀)
local notation "all₀" => (Level.cell x top₀ hub₀)
local notation "ink₀" => (W hub₀)
variable (ws : Physical x s (Fold.bot a) (Fold.hub b₀ a) W)


variable {d₀ D₀ : Ledger F N L} {X : Fin d₀.n → Fin N → F}
    (v : Under x (Fold.bot a) (Fold.hub b₀ a) s d₀ X)
    (orig : AtCell x Y s (Fold.bot a) (Fold.hub b₀ a) d₀)
    {z₀ : Batch.Input F} {src : ℕ → L} (bill : Batch.Shape d₀ D₀ z₀ src)



open Aux Aux.Crossing Bundle
variable {u l j₀ : ℕ} {ev : Mem (Pulse.Event F)} {c back : Bool} {shift : ℤ}
    {φ : Module.Dual F V} {trial : Mem F}
    (pre : Bundle.Stores d₀ (Batch.handle z₀).1)
    (post : Bundle.Stores D₀ (Batch.run z₀).1.1)
    (correct : ∀ i : Fin d₀.n, trial i.val =
      debit x (Fold.top a) (Fold.bot a) (Fold.hub b₀ a) (d₀.price i) (X i))
local notation "before₀" => (Prod.fst (Batch.handle z₀))
local notation "after₀" => (Prod.fst (Prod.fst (Batch.run z₀)))
local notation "dest₀" => (fore b₀ a W X bill)
local notation "step₀" => ((before₀,j₀,trial,wageOn N x bot₀ hub₀,cap x top₀ bot₀ hub₀) : Transfer F)
local notation "freeze₀" => (φ (E bot₀ ink₀))
local notation "from₀" => (φ ∘ Crossing.lookup before₀ (E bot₀ ∘ X))
local notation "to₀" => (φ ∘ Crossing.lookup after₀ (E top₀ ∘ dest₀))

include post in
theorem fresh (i : ℕ) (t : i ∈ support after₀ c \ support before₀ c) :
    c = false ∧ ∃ j : Fin D₀.n, j.val < Batch.width z₀ ∧
    Batch.base z₀+j.val = i ∧ name after₀ j.val = i := by
  obtain ⟨j,h⟩ := mem_pool.mp t.1
  rcases Fringe.split (y:=Batch.install (Batch.bundle z₀)) h with ⟨e,v,p⟩|⟨r,_,m⟩
  · exact ⟨e,⟨j,h.1.trans_eq post.len⟩,v,p,h.2.2⟩
  exact (t.2 (mem_pool.mpr ⟨_,m⟩)).elim

theorem new_read {i : Fin D₀.n} (h : i.val < Batch.width z₀)
    {q₀ q₁ : Fin N} {z : Batch.Fix F} (p : (Batch.run z₀).2 i.val = z)
    (e₀ : z.2.1 = q₀.val) (e₁ : z.2.2 = q₁.val) :
    E top₀ (dest₀ i) = z.1.1 • E top₀ (boost b₀ a W q₁)
      - z.1.2 • E top₀ (boost b₀ a W q₀) := by
  have w := (Fringe.Shape.left bill i h).1
  rw [Nat.zero_add] at w
  change D₀.column i = Batch.vector N ((Batch.run z₀).2 i.val) at w
  rw [fore_new bill i h,w,p,Batch.vector,e₀,e₁,Batch.axis,Batch.axis,
    map_sub,map_smul,map_smul,extend_axis,extend_axis,map_sub,map_smul,map_smul]

end Flood
end NR15.Flag.Ordered
