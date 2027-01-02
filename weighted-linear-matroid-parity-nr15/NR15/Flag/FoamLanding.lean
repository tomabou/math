import NR15.Flag.FoamOpen
import NR15.Flag.FoamArrival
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


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


open NR15.Flag.Aux.Wharf
variable {p₀ : Route} {r₀ : ℕ}
    (shape : Spec (((M,a.val),n,U₀),p₀) C name b r₀)
    (low : n ≤ beginAt p₀)
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux NR15.Flag.Numerical

variable {ξ : Mem ℕ} {E : Pullback F N} {X : ∀ l, Fin (C l).n → Fin N → F}
    {D₀ : Fin N → Fin N → F} {e₀ : Bool} {h₁ : ℕ}
    (same₀ : center p₀ = name b)
    (keep₀ : ∀ l, l ≠ b → Bundle.Stores (C l)
      (prior ((M,a.val),n,U₀) (name l)))
local notation "external₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)

variable (keys₀ : ∀ i : Fin N, ξ i.val = Zone.physical (Aux.Wharf.N p₀) i.val)
local notation "layer₀" => (E (Fold.bot a+1))
local notation "extras₀" => (extension a (Profile.sound r) b)
local notation "early₀" => (Foam.lines s ξ extras₀ (layer₀ ∘ D₀))
local notation "ports₀" => (early₀ ⊔ external₀)
include r c


variable {δ : Sluice.Entry F} {v₀ : Roster.Sheet F} {t₁ : ℤ} {L₂ : Mem F}
theorem brought :
    Foam.Adds s ξ (Level.cell x (Fold.bot a + 1) (tip b))
      (Core.View.heavyStroke x E (Fold.bot a) C b at₀ D₀ X t₁ δ v₀ L₂ n)
      ports₀ := by
  refine ⟨le_sup_right,?_⟩
  intro i m v d e
  have y : i ∈ extras₀ :=
    mem_sdiff.mpr ⟨Fold.in_core.mpr (by rw [← c.here];exact m),
      fun h => v (mem_filter.mp h).2⟩
  exact .inl ⟨i,y,rfl,e,rfl⟩

end Bottom
end NR15.Flag.Ordered
