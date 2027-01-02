import NR15.Flag.VesselOutside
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

include r c current remote walk broad light leaves room keep rate old
theorem supply
    (lower : ∀ a', Fold.Child r.sound a a' → Fold.hub r.sound a' = tip l →
        Ridge.rank r.sound a' < Ridge.rank r.sound a) :
    ∃ W₀, curve₀ W₀ E Y₀ Q₀ (live₀ (name l)) := by
  by_cases h : z.hubs.Broad l.val
  · obtain ⟨a',d,v⟩ := c.lower h
    have b := lower a' d v
    have ok := remote.dock current d b keep rate
    rw [d.1,v] at ok
    have g : fromBook (b₁) U₀ (name l) = z₀ a'.val := by simp [fromBook,index r c d v,old _ d b]
    have f : live₀ (name l) = Bundle.name (z₀ a'.val).1 := by
      funext j
      simp [Aux.Wharf.live,index r c d v,prior,cardAt,g]
    rw [f,g,amount_eq r c d v]
    exact ok
  have h₀ : ¬ IndexStack.wide (tip l) (Level.cell x g₀ (tip l)) := by
    rintro ⟨i,j,m,t,a,b,f⟩
    exact h ⟨i,j,(c.u.child c.room l _).mp m,(c.u.child c.room l _).mp t,a,b,f⟩
  have e : l.val ∈ z.boss ⁻¹' T := by
    change z.boss l.val ∈ T
    rw [l.prop]; exact c.live
  obtain ⟨d,v,t⟩ := c.u.calendar.short r (Calendar.lower c.u.data c.u.calendar c.u.safe)
    c.u.outer c.u.next e (c.u.enters c.room l).1 h₀
  have ok := Vessel.tiny_dock r walk broad light leaves room remote.raw v t h₀
    (remote.leaf a current (tip l) (c.centers.mpr ⟨l,rfl⟩) h₀)
  have f : live₀ (name l) = Epoch.raw p₀.1 ∘ base₀.2 := by
    funext j
    simp [Aux.Wharf.live,leaves_only r c h,cardAt]
  rw [f,amount_zero r c h]
  have g : base₀ = tiny M g₀ (name l) := by
    rw [fromBook,ite_eq_left (leaves_only r c h),depth_at r c]
  rw [g]
  exact ok

end Bottom
end NR15.Flag.Ordered
