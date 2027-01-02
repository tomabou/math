import NR15.Flag.FoamSketch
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

/-- Public columns that can be loaded from other, completed chains. -/
def borrow (Q : Mix.Reg F N) (u : Aux.Wharf.Form F) : Mix.Reg F N :=
  fun d j v => Mix.member (Foam.side u) d j ∧ Q d j v

def stocked (Q : Mix.Reg F N) (u : Aux.Wharf.Form F) :=
  ∀ d j, Mix.member (Foam.side u) d j → ∃ v, Q d j v

theorem borrowed (w : stocked Q₀ boat₀) :
    Mix.Records (Foam.side boat₀) (borrow Q₀ boat₀) := by
  intro d j
  exact ⟨fun h => (w _ _ h).imp (fun _ v => ⟨h,v⟩),by rintro ⟨_,h,_⟩;exact h⟩

def arriving (s : Fin N → ℤ) (ξ : Mem ℕ) (Q : Mix.Reg F N)
    (u : Aux.Wharf.Form F) (p : Level.Sound N x) (a : Fold.Slot x)
    (i : Fin N) (Y : Fin N → Fin N → F) :=
  Foam.lines s ξ (Fold.Core p a \ Fold.Cell p a i) Y ⊔ borrow Q u

include r light c best same₀ off tiny home
theorem pre_arm (d : Bool) :
    (Mix.get (Foam.side boat₀) d).1 ≤ Ridge.piece r.sound a d := by
  have t : Mix.simple (Mix.get (Foam.side boat₀) d) := Mix.classify_orderly _
  rw [← t.card]
  have y := arm_records (C:=C) (U₀:=U₀) (n:=n) (X:=fun _ _ _ => 0) (E:=fun _ => 0) r c same₀
    (fun i h => (off i h).stores.toStores)
  let S := Finset.univ.filter (fun j : TF.Cells C =>
    j.1 ≠ b ∧ (d = false ∨ TF.charcoal C j = true))
  have f : Tile.names (Mix.get (Foam.side boat₀) d) ⊆ S.image at₀ := by
    intro i h
    obtain ⟨v,u,j,f,g,m,_⟩ := (y d i).mp h
    exact mem_image.mpr ⟨⟨u,some j⟩,mem_filter.mpr ⟨mem_univ _,f,g.imp_right decide_eq_true⟩,m⟩
  exact (card_le_card f).trans (card_image_le.trans
    ((pre_width r light c best off tiny home d).trans (Nat.le_add_right _ _)))


theorem pre_ports (w : stocked Q₀ boat₀) :
    Foam.Exactly r.sound a (arriving s ξ Q₀ boat₀ r.sound a (tip b) Y₀)
      (pending boat₀ ξ (Level.count x)) := by
  have h := out_listed (b:=b) r c
  rw [← same₀] at h
  exact Foam.join h light (out_thin r c best) _ _ (borrowed w)
    (pre_arm r light c best same₀ off tiny home)

end Bottom
end NR15.Flag.Ordered
