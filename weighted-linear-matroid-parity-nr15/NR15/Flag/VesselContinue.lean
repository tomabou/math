import NR15.Flag.VesselBow
import NR15.Flag.ClockInit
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

variable {code : Epoch.Codes} {pick : Fold.Slot x → Fin N}
    {Φ : ℕ → Dual F (Fin N → F)} {ξ : Mem ℕ}
    {L : Grid F} {S₀ : Chamber.Cell F N m}
    {D₀ : Station.Stroke F N} {clock₀ : ℕ}
    (eq : tip b = pick a)
    (age : Ridge.Clock r.sound t₀ clock₀)
    (dims : N ≤ code.1)
    (cal : Begins x A τ f pay s y 0) (inc : Growing N x 0)
    (prev : Ridge.line r.sound a a')
    (cof : Vessel.Coffer r.sound code.1 t₀ s ξ E y Φ a' (Ridge.late a') S₀ D₀ Z L)
    (saved : U₀ a'.val = Chamber.card ((M,a'.val),S₀.packet))
local notation "aim₀" => (Sail.heading code (Profile.sound r) t₀ pick a)
local notation "dock₀" => (Aux.Wharf.beginAt aim₀)
local notation "send₀" => (Sail.sailing M U₀ aim₀ a)
local notation "past₀" => (Ridge.address (Prod.fst code) (Profile.sound r) t₀ a')

include r c best eq age dims cal inc light prev cof saved
theorem continuing :
    Vessel.Bow M r.sound a s y E Φ ξ code t₀ pick U₀ Z L S₀ := by
  have a₀ : Zone.endAt code.1 past₀ ≤ dock₀ := by
    refine (age.before dims (age.earlier prev.1)).trans ?_
    change _ ≤ Zone.openAt _ (Ridge.address code.1 r.sound t₀ a)
    unfold Zone.openAt Zone.start Zone.mark
    omega
  have h₀ : Aux.Wharf.last aim₀ ≠ 0 := by
    change Ridge.previous code.1 r.sound t₀ a ≠ 0
    rw [prev.previous]
    exact (Ridge.final_positive ..).ne'
  have h : Fold.hub r.sound a' = tip b := best.2 _ (Ridge.same_child prev)
  refine ⟨?_,?_,cof.cap.trans a₀,
    fun _ _ u => (cof.emitted _ _ u).parent prev.1⟩
  · have v := (Vessel.landing r cof cal inc light rfl).grow (B:=Z) (fun _ _ => rfl) a₀
    rw [prev.1.1,h] at v
    rw [← eq]
    change Vessel.Landed x y s g₀ (tip b) (fromBook (b₁) U₀ (name b)) Z dock₀
      (amount r a z k (limit r.sound) b) S₀
    rw [amount_eq r c prev.1 h,fromBook,index r c prev.1 h,
      ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,saved]
    exact v
  have e : (U₀ a'.val).1 = S₀.packet := congrArg Prod.fst saved
  have u := same_packet (p₀:=aim₀) (n:=dock₀) r c best (congrArg Fin.val eq.symm)
    prev h₀ (by rw [e];exact cof.clear)
  exact e.symm.trans u.symm

end Bottom
end NR15.Flag.Ordered
