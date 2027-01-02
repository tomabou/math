import NR15.Flag.LaceStep
import NR15.Flag.PaleFresh
/-! A pale pulse with the correct immutable pin. The selected
fresh names will be initialized from a physical pair. -/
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

variable {G : Mem F} {S : Set ℕ}
include pre post correct o sum walk v ws
theorem white_load (subset : support before₀ c ⊆ S)
    (p : j₀ ∉ S) (read : G j₀ = freeze₀)
    (e : ev u = Pale.trigger step₀ shift)
    (h : back = false → c = false → ∀ i : Fin D₀.n, i.val < Batch.width z₀ →
      G (Batch.base z₀+i.val) = φ (E top₀ (dest₀ i))) :
    Lace.Works ev u l back c before₀ after₀ from₀ to₀ (support before₀ c) S G := by
  refine ⟨⟨_,pale_hopped (φ:=φ) o sum walk ws v bill pre post correct
    (fun k => p (subset k)) e,read,?_⟩,?_⟩
  · exact fun _ _ f r => (f _ p).symm.trans r
  intro r i y
  obtain ⟨w,j,m,q,l⟩ := fresh post i y
  rw [← l,Function.comp_apply,lookup_at post,l,← q]
  exact h r w j m

end Flood
end NR15.Flag.Ordered
