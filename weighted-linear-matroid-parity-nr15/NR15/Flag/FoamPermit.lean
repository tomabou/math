import NR15.Flag.FoamPrepared
import NR15.Flag.FoamRehearse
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


variable (piles : ∀ a', Fold.Child r.sound a a' →
      Ridge.rank r.sound a' < Ridge.rank r.sound a →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))

variable {U₁ : Mem Card}
    (kept : ∀ a', Fold.Child r.sound a a' →
      Ridge.rank r.sound a' < Ridge.rank r.sound a → U₁ a'.val = U₀ a'.val)
local notation "boat₁" => (Prod.mk ((M,a.val),n,U₁) p₀)
local notation "at₁" => (addr boat₁ C Bottom.name)
local notation "external₁" => (Core.View.externalArms E (Fold.bot a) C b at₁ X)
local notation "layer₀" => (E (Fold.bot a+1))
local notation "extras₀" => (extension a (Profile.sound r) b)
local notation "early₀" => (Foam.lines s ξ extras₀ (layer₀ ∘ D₀))
variable {Q₀ : Mix.Reg F N} {Y₀ : Fin N → Fin N → F}

include r c best kept
theorem returned (w : l ≠ b) :
    fromBook (b₁) U₁ (name l) = fromBook (b₁) U₀ (name l) := by
  by_cases g : z.hubs.Broad l.val
  · obtain ⟨q,g,t⟩ := c.lower g
    simp [fromBook,index r c g t,kept q g (level_below r c best w g t)]
  simp [fromBook,leaves_only r c g]

theorem fresh_arm (w : l ≠ b) (j : ℕ) :
    Aux.Wharf.arm boat₁ (name l) j = Aux.Wharf.arm boat₀ (name l) j := by
  simp only [Aux.Wharf.arm,Aux.Wharf.live,prior,cardAt,returned r c best kept w]

include same₀
theorem admits
    (stores₀ : ∀ l, l ≠ b → Bundle.Stores (C l) (prior ((M,a.val),n,U₁) (name l)))
    (avail : external₁ ≤ Q₀)
    (basis : ∀ i ∈ extras₀, layer₀ (D₀ i) = Y₀ i) :
    early₀ ⊔ external₁ ≤ arriving s ξ Q₀ boat₀ r.sound a (tip b) Y₀ := by
  have y : ∀ l, l ≠ b → Bundle.Stores (C l) (prior D₁ (name l)) := by
    intro l w
    change Bundle.Stores (C l) (fromBook (b₁) U₀ (name l)).1
    rw [← returned r c best kept w]
    exact stores₀ l w
  have v : Mix.Records (Foam.side boat₀) external₀ := arm_records r c same₀ y
  apply sup_le
  · rintro d j e ⟨i,m,g,f,rfl⟩
    exact .inl ⟨i,m,g,f,(basis i m).symm⟩
  intro d j e g
  apply Or.inr
  refine ⟨?_,avail d j e g⟩
  apply v.here (u:=e)
  obtain ⟨l,i,f,a,w,h⟩ := g
  refine ⟨l,i,f,a,?_,h⟩
  exact (fresh_arm r c best kept f i.val).symm.trans w

end Bottom
end NR15.Flag.Ordered
