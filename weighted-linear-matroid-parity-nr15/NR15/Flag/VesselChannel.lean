import NR15.Flag.HarborFire
import NR15.Flag.VesselHere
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


local notation "extra₀" => (extension a (Profile.sound r) b)
local notation "early₀" => (Foam.lines s ξ extra₀ (world₀ ∘ D₀))
local notation "late₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)
local notation "port₀" => (outer a C b boat₀ D₀ X E)
local notation "test₀" => (Torch.Hears (Profile.sound r) Φ a false L)
local notation "mix₀" => (Wedge.Form.val (matrixForm alt))

include r light c mounted shape low ws arms keys
theorem channels (side : early₀ ⊔ late₀ ≤ P₀)
    (heard : ∀ i v, P₀ false i v → test₀ i v)
    (spoken : ∀ i v, addr₀ false i v → test₀ i v) :
    Signal r.sound a C boat₀ D₀ X E Φ L := by
  constructor
  · intro i g
    rw [← keys]
    by_cases m : i ∈ Fold.Cell r.sound a (tip b)
    · exact spoken _ _ (Chamber.physical (mem_filter.mp m).2 (.inl rfl))
    exact heard _ _ (side _ _ _ (.inl ⟨_,mem_sdiff.mpr ⟨g,m⟩,rfl,.inl rfl,rfl⟩))
  intro l j
  have p := located (E:=E) (shift:=shift) r light c mounted shape low ws arms keys
    ⟨l,some j⟩ false (.inl rfl)
  rcases p with e|e
  · exact spoken _ _ e
  exact heard _ _ (side _ _ _ (many_ports r c keys _ _ _ e))

omit light mounted shape low ws arms in
theorem overlap
    (side : early₀ ⊔ late₀ ≤ P₀)
    (here : addr₀ ≤ Q₀)
    (active : Station.Menu.Moor.Active mix₀ P₀ Q₀ G) :
    Mix.Covers mix₀ port₀ (addr₀ ⊔ port₀) G :=
  let h := (many_ports (C:=C) (b:=b) (D₀:=D₀) (X:=X) (E:=E) r c keys).trans side
  Mix.Covers.cut active h (sup_le_sup here h)

end Bottom
end NR15.Flag.Ordered
