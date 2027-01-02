import NR15.Flag.SailReady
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


include r c
include best same₀

theorem same_card (e : Ridge.line r.sound a a') :
    cardAt D₁ (name b) = U₀ a'.val := by
  simp [cardAt,fromBook,index r c e.1 (best.2 _ (Ridge.same_child e))]

theorem same_packet (e : Ridge.line r.sound a a')
    (h : Aux.Wharf.last p₀ ≠ 0) (t : TF.Blank (U₀ a'.val).1) :
    Aux.Wharf.target boat₀ = (U₀ a'.val).1 := by
  have w : tip b = Fold.hub r.sound a' := (best.2 _ (Ridge.same_child e)).symm
  have d : cardAt D₁ (name b) = U₀ a'.val :=
    same_card (p₀:=p₀) (n:=n) (U₀:=U₀) r c best same₀ e
  have v : lowerAt (M,a.val) (name b) = a'.val+1 := index r c e.1 w.symm
  rw [Aux.Wharf.target]
  change (Deck.row row₀ (center p₀)).2 = _
  rw [same₀,at_row r c]
  have g (j : ℕ) : Aux.Wharf.arm boat₀ (name b) j =
      Bundle.name (U₀ a'.val).1 j := by
    simp [Aux.Wharf.arm,Aux.Wharf.live,prior,v,h,d]
  change ((sizeOfCard D₁ (name b),
    tab 0 (sizeOfCard D₁ (name b)) (Aux.Wharf.arm boat₀ (name b))),
    (prior D₁ (name b)).2) = _
  have z : prior D₁ (name b) = (U₀ a'.val).1 := congrArg Prod.fst d
  unfold sizeOfCard
  rw [z]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext k
  by_cases f : k < Bundle.count (U₀ a'.val).1
  · exact (tab_in _ _ f).trans (g k)
  simpa [tab,f,Bundle.name] using (t _ (Nat.le_of_not_gt f)).symm

end Bottom
end NR15.Flag.Ordered
