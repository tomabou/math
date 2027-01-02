import NR15.Flag.VesselBoard
import NR15.Flag.VesselBoarded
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

open Aux
variable {G : Grid F} {V : Mem F} {I : Ids}
local notation "page₀" => (Torch.paper M a I false)
local notation "desk₀" => (bench (boat₀,page₀,G,V,Z))



open NR15.Flag.Numerical NR53.Branched.Rescan.Period
variable {alt : Alt A} {E : Pullback F N} {Q₀ : Mix.Reg F N}
    {t₀ : Fold.Slot x → ℕ} {a₁ : Fold.Slot x}
    {z₀ : Mem Card} {cut : ℕ} {Y₀ : Fin N → Fin N → F}
    (walk : Tide x A τ f pay s y alt E 0)
    (broad : Bound.Broad N x)
    (remote : Vessel.OutsideData r.sound a₁ y s E Y₀ Q₀ p₀.1 t₀ z₀ Z' cut)
    (current : Ridge.under r.sound a₁ a)
    (keep : TagTree.Agrees Z' Z cut)
    (rate : cut ≤ n)
    (old : ∀ a', Fold.Child r.sound a a' → Ridge.rank r.sound a' < Ridge.rank r.sound a →
      U₀ a'.val = z₀ a'.val)
local notation "g₀" => (Fold.bot a + 1)
local notation "live₀" => (Aux.Wharf.live boat₀)
local notation "base₀" => (fromBook (b₁) U₀ (name l))
local notation "weight₀" => (amount r a z k (limit (Profile.sound r)) l)
local notation "curve₀" => (Vessel.Docked x y s g₀ (tip l) base₀ Z n weight₀)

variable {party : ↥(TF.Children z k) → Chamber.Cell F N m}
    (signed : ∀ l : ↥(TF.Children z k), Vessel.Landed x y s (Fold.bot a+1)
      (tip l) (fromBook (M,a.val) U₀ (name l)) Z n
      (amount r a z k (limit r.sound) l) (party l))
    (visits : ∀ l : ↥(TF.Children z k), l ≠ b → Vessel.Docked x y s (Fold.bot a+1)
      (tip l) (fromBook (M,a.val) U₀ (name l)) Z n
      (amount r a z k (limit r.sound) l) (party l) E Y₀ Q₀
      (Aux.Wharf.live (((M,a.val),n,U₀),p₀) (name l)))
local notation "data₀" => (Chamber.Cell.data ∘ party)
local notation "arm₀" => (fun l => Chamber.Cell.value (party l))

variable {S₀ : Chamber.Cell F N m}
    (chosen : Vessel.Landed x y s (Fold.bot a+1) (tip b) (fromBook (M,a.val) U₀ (name b))
      Z n (amount r a z k (limit r.sound) b) S₀)

variable {ξ : Mem ℕ} {P₀ : Mix.Reg F N}
    {D₀ : Fin N → Fin N → F} {X : ∀ l, Fin (C l).n → Fin N → F}
    (authed : ∀ u, Fold.Child r.sound a u →
      Crossing.support (U₀ u.val).1 false ⊆ Ridge.keepers (Aux.Wharf.N p₀) r.sound t₀ u)
local notation "start₀" =>
  (Core.View.enter (Fold.bot a) C b D₀ X (target boat₀) (Chamber.Cell.shift S₀) (beginAt p₀))
local notation "extra₀" => (extension a (Profile.sound r) b)
local notation "early₀" => (Foam.lines s ξ extra₀ ((E g₀) ∘ D₀))
local notation "late₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)
local notation "meta₀" => (Prod.mk ((M,(Fin.val a)),n,z₀) p₀)
local notation "entries₀" => (arriving s ξ Q₀ meta₀ (Profile.sound r) a (tip b) Y₀)

variable {clock₀ : ℕ} (age : Ridge.Clock r.sound t₀ clock₀)
    (dims : N ≤ Aux.Wharf.N p₀)
    (bound : ∀ i : Fin N, Epoch.raw p₀.1 i.val < 3*Aux.Wharf.N p₀)
    (inj : Function.Injective (fun i : Fin N => Epoch.raw p₀.1 i.val))
    (ab : center p₀ = name b)
    (label : Aux.Wharf.base p₀ = Ridge.address (Aux.Wharf.N p₀) r.sound t₀ a)
    (tag : Aux.Wharf.last p₀ = Ridge.previous (Aux.Wharf.N p₀) r.sound t₀ a)
    (target₀ : S₀.packet = target (((M,a.val),n,U₀),p₀))
    (start : n = beginAt p₀)

include r c current remote walk broad light leaves room keep rate old best chosen authed age
    dims bound inj ab label tag target₀ start
theorem load :
    ∃ C θ D₀ X, Boarded r a y b U₀ p₀ Z E ξ t₀ S₀ entries₀ C θ D₀ X := by
  obtain ⟨party,b₁',signed,visits⟩ :=
    boarding r light leaves room c best walk broad remote current keep rate old chosen
  choose θ w using (fun j => (signed j).card)
  let C := Chamber.Cell.data ∘ party
  have t : Spec boat₀ C Bottom.name b (Ridge.rank r.sound a) := by
    apply certified r light c w best age dims bound inj authed ab label
    · rw [tag,label];exact age.previous_low dims
    · rw [tag];exact Ridge.prior_clear
    rw [tag];exact Ridge.has_prior
  subst n
  refine ⟨C,θ,composite z k party,fun l => (party l).value,w,t,authed,together r c signed,
    fun l => (signed l).under,?_,covered r c best old signed visits t⟩
  subst S₀
  exact Vessel.keep_rows chosen.lev chosen.pin target₀
    (fun _ e => (on_child (party:=party) r c e).symm)

end Bottom
end NR15.Flag.Ordered
