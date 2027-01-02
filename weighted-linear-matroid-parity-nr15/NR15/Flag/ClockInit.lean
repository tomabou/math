import NR15.Flag.ClockPins
import NR15.Flag.ClockPlan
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

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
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
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux
variable {t₀ : Fold.Slot x → ℕ} {d₀ : ℕ} {l' : ↥(TF.Children z k)}
   (clock : Ridge.Clock r.sound t₀ d₀)
   (dims : N ≤ Aux.Wharf.N p₀)
   (bound : ∀ i : Fin N, Epoch.raw p₀.1 i.val < 3*Aux.Wharf.N p₀)
   (injective : Function.Injective (fun i : Fin N => Epoch.raw p₀.1 i.val))
   (prior₀ : ∀ q, Fold.Child r.sound a q →
      Crossing.support (U₀ q.val).1 false ⊆ Ridge.keepers (Aux.Wharf.N p₀) r.sound t₀ q)
local notation "live₀" => (Aux.Wharf.live boat₀)
local notation "K₀" => (Aux.Wharf.N p₀)
local notation "bin₀" => (Ridge.keepers K₀ (Profile.sound r) t₀)

variable
   (low : n ≤ beginAt p₀)
   (shape : Spec (((M,a.val),n,U₀),p₀) C name b (Ridge.rank r.sound a))
   (key : Aux.Wharf.base p₀ = Ridge.address (Aux.Wharf.N p₀) r.sound t₀ a)
   (tag : Aux.Wharf.last p₀ = Ridge.previous (Aux.Wharf.N p₀) r.sound t₀ a)
include shape key tag r c mounted prior₀ best

theorem arm_owned (i : Fin (C b).n) :
    Aux.Wharf.arm boat₀ (name b) i.val ∈ bin₀ a := by
  by_cases h : Aux.Wharf.last p₀ = 0
  · rw [Aux.Wharf.arm,ite_eq_left ⟨shape.chosen.symm,h⟩]
    have d := i.isLt.trans_le shape.width
    change i.val < K₀ at d
    refine ⟨a,.self _ _,?_⟩
    change Zone.inside K₀ _ (Aux.Wharf.copy p₀ i.val)
    rw [Aux.Wharf.copy,key]
    exact ⟨Nat.le_add_right _ _,by unfold Zone.endAt Zone.start Zone.mark Zone.span;omega⟩
  rw [Aux.Wharf.arm,ite_eq_right (fun m => h m.2)]
  obtain ⟨q,l⟩ := Ridge.line.exists_iff.mpr
    (Ridge.has_prior (show Ridge.previous (Aux.Wharf.N p₀) r.sound t₀ a ≠ 0 from tag ▸ h))
  exact Ridge.keepers_mono l.under
    (live_used r c mounted prior₀ l.1 (best.2 _ (Ridge.same_child l)) i)

include low light
theorem start_owned :
    Crossing.support (target boat₀) false ⊆ bin₀ a := by
  intro i e
  change i ∈ Crossing.support (Deck.row row₀ (center p₀)).2 false at e
  rw [shape.chosen] at e
  obtain ⟨j,u,_,rfl⟩ := Bundle.mem_pool.mp e
  have g := at_deck r light c mounted shape low
  let y : Fin (C b).n := ⟨j,u.trans_eq (g.stores b).len⟩
  rw [g.names b y]
  exact arm_owned r c mounted best prior₀ shape key tag y

end Bottom
end NR15.Flag.Ordered
