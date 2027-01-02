import NR15.Flag.ClockStamp
import NR15.Flag.WharfProtect
import NR15.Flag.WharfSetup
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
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux
variable {t₀ : Fold.Slot x → ℕ} {d₀ : ℕ} {l' : ↥(TF.Children z k)}
   (clock : Ridge.Clock r.sound t₀ d₀)
   (dims : N ≤ Aux.Wharf.N p₀)
   (bound : ∀ i : Fin N, Epoch.raw p₀.1 i.val < 3*Aux.Wharf.N p₀)
   (injective : Function.Injective (fun i : Fin N => Epoch.raw p₀.1 i.val))
   (prior₀ : ∀ q, Fold.Child r.sound a q →
      Crossing.support (U₀ q.val).1 false ⊆ Ridge.keepers (Aux.Wharf.N p₀) r.sound t₀ q)
local notation "live₀" => (Aux.Wharf.live boat₀)
local notation "K₀" => (Aux.Wharf.N p₀)
local notation "bin₀" => (Ridge.keepers K₀ (Profile.sound r) t₀)

include r c mounted prior₀

theorem live_origin (l : ↥(TF.Children z k)) (i : Fin (C l).n) :
    live₀ (name l) i.val = Epoch.raw p₀.1 (θ₀ l (some i)).val ∨
    ∃ a', Fold.Child r.sound a a' ∧ Fold.hub r.sound a' = tip l ∧
      live₀ (name l) i.val ∈ bin₀ a' := by
  by_cases w : z.hubs.Broad l.val
  · obtain ⟨q,h,e⟩ := c.lower w
    refine .inr ⟨q,h,e,prior₀ q h ?_⟩
    have a₁ : i.val < Bundle.count (fromBook (b₁) U₀ (name l)).1 :=
      i.isLt.trans_eq (mounted l).stores.len.symm
    rw [fromBook,index r c h e] at a₁
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at a₁
    refine Bundle.mem_pool.mpr ⟨_,a₁,.inl rfl,?_⟩
    simp [Aux.Wharf.live,prior,cardAt,fromBook,index r c h e]
  left
  have v : (cardAt (D₁) (name l)).2 i.val = (θ₀ l (some i)).val :=
    (mounted l).pos.exact_pos _
  rw [Aux.Wharf.live]
  change (if lowerAt (b₁) (name l)=0 then _ else _) = _
  rw [ite_eq_left (leaves_only r c w),v]

theorem live_used (d : Fold.Child r.sound a a') (q₁ : Fold.hub r.sound a' = tip l)
    (i : Fin (C l).n) :
    live₀ (name l) i.val ∈ bin₀ a' := by
  refine prior₀ _ d ?_
  have y : i.val < Bundle.count (fromBook (b₁) U₀ (name l)).1 :=
    i.isLt.trans_eq (mounted l).stores.len.symm
  rw [fromBook,index r c d q₁] at y
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at y
  refine Bundle.mem_pool.mpr ⟨_,y,.inl rfl,?_⟩
  simp [Aux.Wharf.live,prior,cardAt,fromBook,index r c d q₁]

end Bottom
end NR15.Flag.Ordered
