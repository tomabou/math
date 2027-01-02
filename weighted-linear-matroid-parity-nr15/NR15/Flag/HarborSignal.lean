import NR15.Flag.CopperDock
import NR15.Flag.WharfSetup
import NR15.Flag.ChamberBridge
import NR15.Flag.CopperActive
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

/-- Values required before the principal elimination. This includes physical
rows from the whole core, and all arms with their current working names. -/
structure Signal (p : Level.Sound N x) (a : Fold.Slot x) (C : ↥(TF.Children z k) → Ledger F N (Fin m))
    (B : Aux.Wharf.Form F) (D : Fin N → Fin N → F) (X : ∀ l, Fin (C l).n → Fin N → F)
    (E : Pullback F N) (Φ : ℕ → Dual F (Fin N → F)) (L : Grid F) : Prop where
  physical : ∀ i ∈ Fold.Core p a, Torch.Hears p Φ a false L
    (Zone.physical (Aux.Wharf.N B.2) i.val) (E (Fold.bot a+1) (D i))
  arms : ∀ l (j : Fin (C l).n), Torch.Hears p Φ a false L
    (Aux.Wharf.arm B (name l) j.val) (E (Fold.bot a+1) (X l j))

variable (listen : Signal r.sound a C (((M,a.val),n,U₀),p₀) D₀ X E Φ L)
include r c listen

theorem Signal.input (i : TF.Cells C) :
    Torch.Hears r.sound Φ a false L (map₀ i) (world₀ (sources₀ i)) := by
  rcases i with ⟨l,_|j⟩
  · exact listen.physical _ (c.site.mpr ((z.belongs _).symm.trans
      ((congrArg z.boss (z.hubs.own _)).trans l.prop)))
  exact listen.arms _ _

include keys actual in
theorem Signal.row (i : Fin N) (h : i ∈ Fold.Core r.sound a) :
    sheet₀ (ξ i.val) = Φ read₀ (world₀ (D₀ i)) := by
  rw [keys]
  exact (listen.physical i h).read

include light mounted ws arms actual link
theorem Signal.trial (i : TF.Cells C) :
    sheet₀ (map₀ i) = Shadow.Screen.read C sources₀ i :=
  (Signal.input r c listen i).read.trans
    (Torch.heavy_view r (scene r light c mounted) c.here link (actual a false)
      (Shadow.Screen.on_parent (Flood.ready (scene r light c mounted) ws arms) i))

include shape low in
theorem Signal.basis (i : TF.Cells C) :
    Copper.basis com₀ (at₀ i) = Shadow.Screen.read C sources₀ i :=
  Copper.lifted (prepared r light c mounted shape low)
    (Signal.trial r light c mounted ws arms link actual listen) i

end Bottom
end NR15.Flag.Ordered
