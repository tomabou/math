import NR15.Flag.WharfBench
import NR15.Flag.WharfSource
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
    (shape : Spec (((M,a.val),n,U₀),p₀) C name b r₀)
    (low : n ≤ beginAt p₀)
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux
variable {G : Grid F} {V : Mem F} {I : Ids}
local notation "page₀" => (Torch.paper M a I false)
local notation "desk₀" => (bench (boat₀,page₀,G,V,Z))

include c r

theorem opening : Torch.base page₀ = Drain.before R p h (R.hub k) := by
  change Pale.Slip.wage (page₀).1.1 (Pale.Slip.lastDepth (page₀).1.1+1) (Torch.pivot page₀) = _
  rw [Torch.last r,Torch.pin r,Torch.cost r,← c.here]
  exact c.u.outer.price c.room r.sums r.sound.own

theorem duration : (Torch.swing page₀).toNat = (h (R.hub k)).1 := by
  have w : Torch.rise page₀ = p (R.hub k) := by
    change Pale.Slip.wage (page₀).1.1 (Pale.Slip.lastDepth (page₀).1.1) (Torch.pivot page₀) = _
    rw [Torch.last r,Torch.pin r,Torch.cost r,← c.here]
    exact c.u.slice.price c.room.le r.sums r.sound.own
  rw [Torch.swing,w,opening r c,upper_price]
  omega

include light mounted
theorem scene : Aux.Scene x A τ f pay y (Fold.bot a) T z q k C :=
  ⟨c.u,c.live,c.room,light.binary,r.sound.own,r.sums,fun l => (mounted l).valid⟩

include shape low
theorem prepared :
    Copper.Setup C b name at₀ (Aux.Wharf.loc boat₀ C name)
      (amount r a z k W) Fin.val desk₀ := by
  have h₁ := at_deck r light c mounted shape low
  exact ⟨h₁,shape.chosen,Aux.Wharf.locate h₁,opening r c,duration r c,shape.limits,
    at_tag r c mounted shape low⟩

end Bottom
end NR15.Flag.Ordered
