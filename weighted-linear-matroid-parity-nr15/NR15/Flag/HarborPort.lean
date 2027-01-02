import NR15.Flag.HarborSignal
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

def outer (a : Fold.Slot x) (C : ↥(TF.Children z k) → Ledger F N (Fin m))
    (b : ↥(TF.Children z k)) (B : Aux.Wharf.Form F)
    (D : Fin N → Fin N → F) (X : ∀ l, Fin (C l).n → Fin N → F)
    (E : Pullback F N) : Mix.Reg F N :=
  fun γ i v => ∃ t : TF.Cells C, t.1 ≠ b ∧ (γ = false ∨ TF.charcoal C t = true) ∧
    Aux.Wharf.loc B C name t = i ∧ E (Fold.bot a+1) (Flood.inputs C D X t) = v
local notation "port₀" => (outer a C b boat₀ D₀ X E)
include r light c mounted shape low
theorem start_live
    (u : Physical x s (Fold.bot a+1) (tip b) D₀)
    (v : Under x (Fold.bot a+1) (tip b) s (C b) (X b)) :
    Chamber.Live x y s start₀ := by
  have d := at_deck r light c mounted shape low
  have w : target boat₀ = (Deck.row row₀ (name b)).2 := by rw [Aux.Wharf.target,shape.chosen]
  refine ⟨(mounted b).valid,u,v,?_,?_⟩
  · change Bundle.Stores _ (target boat₀)
    rw [w]; exact d.stores _
  intro i
  change Bundle.name (target boat₀) i.val < _
  let t : Fin (C b).n := i
  rw [w,d.names b t]
  exact shape.limits _

include keys ws arms
theorem located (i : TF.Cells C) (γ : Bool) (h : γ = false ∨ TF.charcoal C i = true) :
    (addr₀ ⊔ port₀) γ (map₀ i) (world₀ (sources₀ i)) := by
  by_cases u : i.1 = b
  · left
    rcases i with ⟨l,_|j⟩
    · change l = b at u
      subst l
      have e := keys (tip b)
      have v : (map₀ ⟨b,none⟩) = uid₀ (tip b) := e.symm
      rw [v]
      exact Chamber.physical (c.u.enters c.room b) (h.imp_right of_decide_eq_true)
    change l = b at u
    subst l
    have e : map₀ ⟨b,some j⟩ = Chamber.Cell.key start₀ j := by
      change at₀ ⟨b,some j⟩ = Bundle.name (target boat₀) j.val
      rw [Aux.Wharf.target,shape.chosen]
      exact ((at_deck r light c mounted shape low).names b j).symm
    rw [e]
    exact Chamber.arm (start_live r light c mounted shape low (ws b) (arms b))
      (h.imp_right of_decide_eq_true)
  exact .inr ⟨i,u,h,rfl,rfl⟩

include link remote actual listen in
theorem dock_ready
    (active : Mix.Covers (matrixForm alt).val port₀ (addr₀ ⊔ port₀) G) :
    TF.Docked C b name at₀ (amount r a z k W) Fin.val (Copper.request com₀) :=
  Copper.docked (Flood.ready (scene r light c mounted) ws arms) c.u.data.clean remote
    (prepared r light c mounted shape low) active (fun i h _ y => ⟨i,h,y,rfl,rfl⟩)
    (located r light c mounted shape low ws arms keys)
    (Signal.trial r light c mounted ws arms link actual listen)

end Bottom
end NR15.Flag.Ordered
