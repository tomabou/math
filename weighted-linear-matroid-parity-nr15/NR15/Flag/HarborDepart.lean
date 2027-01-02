import NR15.Flag.HarborPort
import NR15.Flag.EntranceSolve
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


open NR15.Flag.Numerical
variable {E : Pullback F N} {alt : Alt A} {ξ : Mem ℕ}
    {Φ : ℕ → Dual F (Fin N → F)}
    {L : Grid F} {D₀ : Fin N → Fin N → F} {X : ∀ l, Fin (C l).n → Fin N → F}
    {P₀ Q₀ : Mix.Reg F N}
    (ws : ∀ l : ↥(TF.Children z k), Physical x s (Fold.bot a+1) (tip l) D₀)
    (arms : ∀ l, Under x (Fold.bot a+1) (tip l) s (C l) (X l))
    (tide : Tide x A τ f pay s y alt E 0)
    (link : E (Fold.bot a) = (E (Fold.bot a+1)).comp (Shadow.back z))
    (remote : Shadow.Remote (matrixForm alt) (E (Fold.bot a+1)) z.hubs)
    (actual : Torch.Actual r.sound E Φ)
    (keys : ∀ i : Fin N, ξ i.val = Zone.physical (Aux.Wharf.N p₀) i.val)
local notation "world₀" => (E (Fold.bot a+1))
local notation "key₀" => (Zone.physical (Aux.Wharf.N p₀))
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "read₀" => (Torch.code (Fin.val a) false)
local notation "sheet₀" => (L read₀)
local notation "com₀" => (bench (boat₀,page₀,G,sheet₀,Z))
local notation "map₀" => (Aux.Wharf.loc boat₀ C Bottom.name)
local notation "sources₀" => (Flood.inputs C D₀ X)

variable (listen : Signal r.sound a C (((M,a.val),n,U₀),p₀) D₀ X E Φ L)
    {shift : ℤ}
local notation "start₀" =>
  (Core.View.enter (Fold.bot a) C b D₀ X (target boat₀) shift (beginAt p₀))
local notation "addr₀" => (Chamber.content x E s uid₀ start₀)
local notation "scope₀" => (TF.heavyArms C b)

open Bundle NR15.Root.Flag
variable {J : Relay.Solver F} {out : Copper.Reply F}
    (ok : NR15.Root.TF.Sound F J)
    (cap : N ≤ Aux.Wharf.N p₀)
    (inj : Function.Injective (fun i : Fin N => ξ i.val))
local notation "port₀" => (outer a C b boat₀ D₀ X E)
local notation "task₀" => ((com₀,page₀,ξ,shift,pin p₀) : Copper.Order F)
local notation "amt₀" => (amount r a z k W)
local notation "tag₀" => (@Fin.val m)
local notation "b₀₀" => (beginAt p₀)
local notation "p₁" => (pin p₀)
local notation "size₀" => (Fintype.card (TF.Cells C))
local notation "scale₀" => (NR15.Root.TF.scale size₀)
local notation "heat₀" => (Prod.fst (h (R.hub k)))
local notation "fee₀" => (NR15.Root.TF.fee scope₀ (TF.charcoal C) size₀)
local notation "bill₀" => (3*fee₀ + Prod.fst (Torch.seats page₀) : ℕ)
local notation "target₀" => (target boat₀)
local notation "active₀" => (Mix.Covers (Wedge.Form.val (matrixForm alt)) port₀ (addr₀ ⊔ port₀) G)

include r c mounted
theorem wings : Nonempty (TF.Wing C b) := by
  have v := nontiny r c (fun l => (mounted l).valid) b
  exact ⟨⟨some ⟨0,v⟩,Option.some_ne_none _⟩⟩

variable [Nonempty (TF.Wing C b)]
include light mounted shape low ws arms link remote actual keys listen best ok
theorem deployed (g : active₀) :
    ∃ w : Copper.Reply F,
      Copper.Built J task₀ (w,Copper.entry (task₀,w)) (bill₀:ℝ) ∧
      w.1.2 = Copper.basis com₀ ∧
      Core J C b at₀ amt₀ tag₀ b₀₀ target₀ w.1.1 w.2.1 Z ∧
      w.2.2 = Core.block w.1.1 b₀₀ w.2.1 Z heat₀ ∧
      TagTree.Agrees Z w.2.2.2.2 b₀₀ ∧
      ∃ u : Core.View C b at₀ b₀₀ w.1.1, Core.Arrived q amt₀ tag₀ target₀ w.2.1 Z u := by
  have thick : 2 ≤ size₀ - 1 := by
    rw [width_eq r light c mounted]
    have := enough_arms r.sound a
    omega
  have p := dock_ready (I:=I) r light c mounted shape low ws arms link remote actual keys listen g
  exact Copper.done (scene r light c mounted) (prepared r light c mounted shape low) p
    ok thick best.1

end Bottom
end NR15.Flag.Ordered
