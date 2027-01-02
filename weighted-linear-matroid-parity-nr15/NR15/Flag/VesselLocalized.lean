import NR15.Flag.FoamStock
import NR15.Flag.FoamPrepared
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

open Aux NR15.Flag.Numerical

variable {ξ : Mem ℕ} {E : Pullback F N} {X : ∀ l, Fin (C l).n → Fin N → F}
    {D₀ : Fin N → Fin N → F} {e₀ : Bool} {h₁ : ℕ}
    (same₀ : center p₀ = name b)
    (keep₀ : ∀ l, l ≠ b → Bundle.Stores (C l)
      (prior ((M,a.val),n,U₀) (name l)))
local notation "external₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)

variable (off : ∀ l, l ≠ b → Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (tiny : (C b).n = 0) (home : θ₀ b none = tip b)

variable {Q₀ : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F}
    {q' : Fold.Slot x}
variable (piles : ∀ a', Fold.Child r.sound a a' →
      Ridge.rank r.sound a' < Ridge.rank r.sound a →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))

variable (raw : ∀ u (j : Fin N), j ∈ Fold.Core r.sound a → Beam.want s u j →
      ∃ v, Q₀ u (Epoch.raw p₀.1 j.val) v)
    (supplies : ∀ a', Fold.Child r.sound a a' →
      Ridge.rank r.sound a' < Ridge.rank r.sound a →
      ∀ u i, i ∈ Bundle.pool (U₀ a'.val).1 u → ∃ v, Q₀ u i v)

include r light c best same₀ raw supplies

include off in
theorem stocked_inside : stocked Q₀ boat₀ := by
  intro d j g
  have v : Tile.names (Foam.index boat₀) = DNS.names (name (z:=z) (k:=k)) :=
    (listed r c).1
  rw [Foam.mem_side,v,same₀] at g
  obtain ⟨i,m,h,o,u₁,w,rfl⟩ := g
  obtain ⟨l,_,rfl⟩ := mem_image.mp m
  have e : l ≠ b := fun q => h (congrArg name q)
  have f : Aux.Wharf.arm boat₀ (name l) o = Aux.Wharf.live boat₀ (name l) o := by
    simp [Aux.Wharf.arm,same₀,h]
  rw [f]
  by_cases g : z.hubs.Broad l.val
  · obtain ⟨q,g,t⟩ := c.lower g
    apply supplies q g (level_below r c best e g t)
    apply Bundle.mem_pool.mpr
    have y : Bundle.located (prior D₁ (name l)) d
        (Bundle.name (prior D₁ (name l)) o) o := ⟨u₁,w,rfl⟩
    simp [prior,cardAt,fromBook,index r c g t] at y
    refine ⟨o,?_⟩
    simpa [Aux.Wharf.live,prior,cardAt,fromBook,index r c g t] using y
  let i : Fin (C l).n := ⟨o,u₁.trans_eq (off l e).stores.len⟩
  have u : (cardAt D₁ (name l)).2 o = (θ₀ l (some i)).val :=
    (off l e).pos.exact_pos i
  rw [Aux.Wharf.live]
  change ∃ v, Q₀ d (if lowerAt (b₁) (name l)=0 then _ else _) v
  rw [ite_eq_left (leaves_only r c g),u]
  apply raw
  · have z₀ : tip l ∈ Fold.Children r.sound a := c.centers.mpr ⟨l,rfl⟩
    obtain ⟨_,v⟩ := mem_filter.mp z₀
    obtain ⟨j₁,h₁⟩ := v
    obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
    exact Fold.in_core.mpr (Fold.within r.sound (Fold.in_core.mp h₂) h₃ (Nat.le_succ _) ((off l e).pos.inside _))
  apply w.imp_right
  intro y
  rw [light,← (off l e).pos.color i,(off l e).stores.color]
  change Bundle.black (prior D₁ (name l)) i.val = true at y
  change TF.tone (Bundle.black (prior D₁ (name l)) i.val) = 1
  rw [y];rfl

include leaves room piles in
theorem supplied_inside : stocked Q₀ boat₀ := by
  obtain ⟨C,θ,e,g,y⟩ := rehearse r light leaves room c best piles
  exact stocked_inside r light c best same₀ e raw supplies

end Bottom
end NR15.Flag.Ordered

