import NR15.Flag.VesselSupply
import NR15.Flag.VesselComposite
import NR15.Flag.VesselContinue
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

include r c current remote walk broad light leaves room keep rate old chosen best
theorem boarding :
    ∃ party : ↥(TF.Children z k) → Chamber.Cell F N m,
      party b = S₀ ∧
      (∀ l, Vessel.Landed x y s g₀ (tip l) (fromBook (M,a.val) U₀ (name l))
        Z n (amount r a z k (limit r.sound) l) (party l)) ∧
      (∀ l, l ≠ b → Vessel.Docked x y s g₀ (tip l) (fromBook (M,a.val) U₀ (name l))
        Z n (amount r a z k (limit r.sound) l) (party l) E Y₀ Q₀ (live₀ (name l))) := by
  have go (l : ↥(TF.Children z k)) (e : l ≠ b) :=
    supply (l:=l) (p₀:=p₀) r light leaves room c walk broad remote current keep rate old
      (fun a' u h => level_below r c best e u h)
  let party (l) := if e : l=b then S₀ else (go l e).choose
  have sit : party b = S₀ := dite_eq_left rfl
  have v (l : ↥(TF.Children z k)) (e : l ≠ b) :
      Vessel.Docked x y s g₀ (tip l) (fromBook (M,a.val) U₀ (name l))
        Z n (amount r a z k (limit r.sound) l) (party l) E Y₀ Q₀ (live₀ (name l)) := by
    rw [show party l = (go l e).choose from dite_eq_right e]
    exact (go l e).choose_spec
  refine ⟨party,sit,?_,v⟩
  intro l
  by_cases e : l=b
  · rw [e,sit]
    exact chosen
  exact (v l e).toLanded

end Bottom
end NR15.Flag.Ordered
