import NR15.Flag.HearthSend
import NR15.Flag.HarborClosed
import NR15.Flag.HearthDone
import NR15.Flag.HarborStage
import NR15.Flag.HarborDepart
import NR15.Flag.HearthRate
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

include r light c mounted best z₀ in
theorem heavy_due : (bill₀:ℝ) ≤ price₀ := by
  have g := assign_actual r c mounted light
  have a₀ : #(Fold.Core r.sound a) ≤ Ridge.rows r.sound a false :=
    card_le_card (Fold.shrink _ _)
  have a₁ : #(Fold.black x (Fold.Core r.sound a)) ≤ Ridge.rows r.sound a true :=
    card_le_card (filter_subset_filter _ (Fold.shrink _ _))
  have t := width_eq r light c mounted
  have u : (Torch.seats page₀).1 = #(Fold.Core r.sound a) := (r.more a).core.card
  have e : size₀ ≤ Aux.Wharf.N p₀ :=
    t.trans_le ((full_count _ _).trans z₀.dims)
  exact z₀.black
    (Ridge.black_cost z₀.dims z₀.dark (t.trans_le a₀)
      ((g.dark_count r c light.white).trans a₁)
      (Nat.succ_le_succ (g.quota r c best light.white))
      (Nat.succ_le_succ (g.dark_quota r c best light.white)))
    (u.trans_le a₀)
    (show scale₀ ≤ NR15.Root.TF.scale (Aux.Wharf.N p₀) from
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (logFactor_mono (Nat.succ_le_succ e)) _))



include r c light mounted best z₀ keys tide receipt block
theorem heavy_submit
    (stage : sealed₀) (bill : Copper.Built J task₀ (out,xfer₀) (bill₀:ℝ)) :
    Hearth.submitted J δ req₀ trial₀ price₀ :=
  stage.toStage.submit (a₀:=job₀) (d:=false) (G:=L) (Z₁:=last₀) z₀ (core_seats r c u) (fun _ => rfl) (z₀.injective keys)
    (z₀.outside keys) tide light bill (heavy_due r light c mounted best z₀)
    (result_eq (I:=I) (E:=E) (G:=G) (ξ:=ξ) (L:=L) (D₀:=D₀) (X:=X) (shift:=shift) r u receipt block) rfl rfl

end Bottom
end NR15.Flag.Ordered
