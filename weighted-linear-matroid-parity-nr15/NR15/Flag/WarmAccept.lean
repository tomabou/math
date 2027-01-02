import NR15.Flag.VesselPermission
import NR15.Flag.WarmBurn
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

open Station.Menu
variable [Nonempty (TF.Wing C b)] {j₀ l₁ : ℕ}
    (core : Core J C b (addr (Prod.mk ((M,a.val),n,U₀) p₀) C Bottom.name) (amount r a z k W) (@Fin.val m) (beginAt p₀) (target (Prod.mk ((M,a.val),n,U₀) p₀)) out.1.1 out.2.1 Z)
    (u : Core.View C b (addr (Prod.mk ((M,a.val),n,U₀) p₀) C Bottom.name) (beginAt p₀) out.1.1)
    (receipt : Core.Arrived q (amount r a z k W) (@Fin.val m) (target (Prod.mk ((M,a.val),n,U₀) p₀)) out.2.1 Z u)
    (basis : out.1.2 = Copper.basis (bench ((Prod.mk ((M,a.val),n,U₀) p₀),(Torch.paper M a I false),G,(L (Torch.code (Fin.val a) false)),Z)))
    (scale : NR15.Root.TF.scale (Aux.Wharf.N p₀)+6 ≤ j₀)
    (test : Nat.log 2 N ≤ l₁)
    (rk : r₀ = Ridge.rank r.sound a)
local notation "xfer₀" => (Copper.entry (task₀,out))
local notation "end₀" => (Core.View.exit u (Fold.bot a) D₀ X (shift+Torch.swing page₀))
local notation "stroke₀" =>
  (Core.View.heavyStroke x E (Fold.bot a) C b at₀ D₀ X shift xfer₀ (Prod.fst (Prod.fst out))
    (Prod.snd (Prod.fst out)) b₀₀)
local notation "order₀" =>
  ((row₀,center p₀,locator row₀ (Aux.Wharf.N p₀)) : Station.Menu.Black)
local notation "cards₀" => (Station.Menu.black F order₀)

variable {δ : ℝ} {R₀ H₀ S₀ L₀ : ℕ}
    (z₀ : Chamber.Means δ r.sound (Aux.Wharf.N p₀) R₀ H₀ S₀ L₀ j₀ l₁)
    (block : out.2.2 = Core.block out.1.1 (beginAt p₀) out.2.1 Z (h (R.hub k)).1)
    (kept : TagTree.Agrees Z out.2.2.2.2 (beginAt p₀))
local notation "col₀" => (Torch.audience a false)
local notation "room₀" => (S₀*H₀)
local notation "job₀" => (((boat₀,page₀,G,sheet₀,Z),ξ,shift) : Hearth.Job F)
local notation "req₀" => (((job₀,col₀,room₀,l₁),L) : Hearth.Demand F)
local notation "last₀" => (Prod.snd (Prod.snd (Core.block (Prod.fst (Prod.fst out)) b₀₀
  (Prod.fst (Prod.snd out)) Z heat₀)))
local notation "ink₀" => (TF.tagCost C scope₀ amt₀)
local notation "trial₀" => (Chamber.trace x a false stroke₀ cards₀ end₀ last₀ page₀ ξ L room₀ l₁)
local notation "price₀" => (Chamber.due δ (Aux.Wharf.N p₀) R₀ H₀ S₀ L₀ (Profile.sound r) a)
local notation "sealed₀" => (Chamber.Done s uid₀ E y τ f (Profile.sound r) a (Aux.Wharf.N p₀)
  j₀ l₁ start₀ end₀ stroke₀ cards₀ Z ink₀ Φ false trial₀)
local notation "pack₀" => (Chamber.issued stroke₀ cards₀ end₀ last₀)



variable {t₀ : Fold.Slot x → ℕ}
    {D₃ : Station.Stroke F N}
    (base₀ : Aux.Wharf.base p₀ = Ridge.address (Aux.Wharf.N p₀) r.sound t₀ a)
local notation "sub₀" => (Aux.Wharf.N p₀)
local notation "keep₀" => (Ridge.keepers sub₀ (Profile.sound r) t₀ a)
local notation "node₀" => (Chamber.node x E start₀)
local notation "seat₀" => (Level.cell x (Fold.bot a+1) (tip b))
local notation "extra₀" => (extension a (Profile.sound r) b)
local notation "early₀" => (Foam.lines s ξ extra₀ (world₀ ∘ D₀))
local notation "late₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)
local notation "name₀" => (Crossing.support target₀ false)
open Aux.Vessel

variable (n₀ : n = beginAt p₀)
    (bound₀ : W = limit r.sound)
    (hit : Keeps r a W q C b J Z p₀ n U₀ out u)

variable {turn : ℕ} (w : Cassette.History F)
    (used : Crossing.support (target (((M,a.val),n,U₀),p₀)) false ⊆
      Ridge.keepers (Aux.Wharf.N p₀) r.sound t₀ a)
    (heads : 0 < turn → D₃.pivot = tip b ∧ Station.named D₃ = Aux.Wharf.last p₀ ∧
      Aux.Wharf.last p₀ ≠ 0)

variable {A₁ : Chamber.Cell F N m}
    (ready₀ : Boarded r a y b U₀ p₀ Z E ξ t₀ A₁ P₀ C θ₀ D₀ X)
    (tag₁ : Aux.Wharf.last p₀ = Ridge.previous (Aux.Wharf.N p₀) r.sound t₀ a)
local notation "port₁" => (Chamber.content x E s uid₀ A₁)
local notation "shift₁" => (Chamber.Cell.shift A₁)
local notation "list₁" => (Prod.mk ((M,(Fin.val a)),b₀₀,U₀) p₀)
local notation "start₁" =>
  (Core.View.enter (Fold.bot a) C b D₀ X (target list₁) shift₁ b₀₀)
local notation "outer₁" => (outer a C b list₁ D₀ X E)
local notation "hold₁" => (Chamber.content x E s uid₀ start₁)
local notation "node₁" => (Chamber.node x E start₁)
local notation "side₁" => (Core.View.externalArms E (Fold.bot a) C b
  (addr list₁ C Bottom.name) X)
local notation "test₁" => (Torch.Hears (Profile.sound r) Φ a false L)
local notation "mix₁" => (Wedge.Form.val (matrixForm alt))
local notation "req₁" => (((((list₁,page₀,G,sheet₀,Z),ξ,shift₁),col₀,room₀,l₁),L)
  : Hearth.Demand F)
local notation "ink₁" => (TF.tagCost C scope₀ (amount r a z k (limit (Profile.sound r))))
local notation "order₁" => ((cargo list₁,center p₀,locator (cargo list₁) sub₀) : Station.Menu.Black)
local notation "cards₁" => (Station.Menu.black F order₁)

variable {o' : Copper.Reply F}
local notation "warm₁" => ((req₁,o') : Warm.Request F)

include r light c best keys base₀ ready₀ tag₁ heads w tide link actual z₀
theorem register_black
    (u' : Core.View C b (addr list₁ C Bottom.name) b₀₀ o'.1.1)
    (continues : Keeps r a (limit r.sound) q C b J Z p₀ b₀₀ U₀ (Warm.reply warm₁) u')
    (heard : ∀ i v, P₀ false i v → test₁ i v)
    (spoken : ∀ i v, port₁ false i v → test₁ i v)
    :
    ∃ (result : Hearth.Seal F) (reply : Copper.Reply F) (b₁' : Chamber.Cell F N m)
      (d₁ : Station.Stroke F N),
      Warm.Price warm₁ δ price₀ ∧ Warm.dark warm₁ = (result,reply) ∧
      Vessel.Black r a A pay s y J p₀ Z U₀ start₁ b₁' reply E d₁ ∧
      b₁' = Core.View.exit u' (Fold.bot a) D₀ X (shift₁+Torch.swing page₀) ∧
      b₁'.data = u'.result ∧ b₁'.packet = reply.2.2.1 ∧
      reply.2.2.2.2 = result.1.2.1 ∧
      Chamber.Done s uid₀ E y τ f r.sound a sub₀ j₀ l₁
        start₁ b₁' d₁ cards₁ Z ink₁ Φ false result ∧
      Coffer r.sound sub₀ t₀ s ξ E y Φ a false b₁' d₁ result.1.2.1 result.2 ∧
      (0 < turn → Station.Joined node₁ D₃ d₁) ∧
      Foam.Adds s ξ (node₁).chart.dom d₁ P₀ := by
  have side : early₀ ⊔ side₁ ≤ P₀ := ready₀.included
  have m : hold₁ ≤ port₁ := ready₀.selected.here
  have s₁ := channels (shift:=shift₁) r light c ready₀.marks ready₀.layout le_rfl
    ready₀.surface ready₀.values keys side heard (fun i v y => spoken i v (m _ _ _ y))
  have f₁ := start_owned r light c ready₀.marks best ready₀.owner le_rfl ready₀.layout base₀ tag₁
  exact repeat_black (out:=Warm.reply warm₁) (I:=I) (G:=G) (o:=o') r light c ready₀.marks best ready₀.layout le_rfl ready₀.surface
    ready₀.values tide link actual keys s₁ u' rfl z₀ base₀ rfl rfl continues w f₁ heads rfl side

end Bottom
end NR15.Flag.Ordered
