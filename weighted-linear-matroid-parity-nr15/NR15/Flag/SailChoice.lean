import NR15.Flag.SailDeck
import NR15.Flag.SlotSelect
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

variable (raw : ∀ u (j : Fin N), Beam.want s u j →
      ∃ v, Q₀ u (Epoch.raw p₀.1 j.val) v)
    (supplies : ∀ a', Fold.Child r.sound a a' →
      Ridge.rank r.sound a' < Ridge.rank r.sound a →
      ∀ u i, i ∈ Bundle.pool (U₀ a'.val).1 u → ∃ v, Q₀ u i v)

def Worth (p : Level.Sound N x) (a : Fold.Slot x) (j : Fin N) :=
  (∃ i ∈ Fold.Cell p a j, i ≠ j ∧ i ≠ Fold.hub p a) ∧
    ∀ t, Fold.Heavy p a t → Fold.hub p t = j

include r c
include best in
theorem worth : Worth r.sound a (tip b) := by
  obtain ⟨i,⟨f,g⟩,h⟩ := best.1
  rw [c.here] at h
  exact ⟨⟨i,(c.cell b).mpr f,g,h⟩,best.2⟩

theorem elect (v : Worth r.sound a i) :
    ∃ b : ↥(TF.Children z k), Best r.sound a z k b ∧ tip b = i := by
  obtain ⟨l,j,h,d⟩ := v.1
  have m : i ∈ Fold.Children r.sound a :=
    mem_filter.mpr ⟨mem_univ _,l,j⟩
  obtain ⟨u,w⟩ := c.centers.mp m
  have e : tip u = i := w
  refine ⟨u,⟨⟨l,⟨(c.cell u).mp (by rw [w];exact j),h.trans_eq w.symm⟩,?_⟩,
    fun a₁ p => (v.2 a₁ p).trans w.symm⟩,e⟩
  rw [c.here];exact d

theorem found : ∃ j, Worth r.sound a j ∧ select (b₁) = j.val := by
  obtain ⟨b,w,t⟩ := selected r c
  exact ⟨_,worth r c w,t⟩

end Bottom
open Aux

variable {pick : Fold.Slot x → Fin N} (calendar : Begins x A τ f pay s y 0)
    (growth : Growing N x 0)
include r growth calendar in
theorem Bottom.worthy (a : Fold.Slot x) :
    ∃ j, Bottom.Worth r.sound a j ∧ Bottom.select (M,a.val) = j.val := by
  have e := growth (Fold.bot a) (Nat.zero_le _) (Fold.hub r.sound a)
    (Fold.wide (Fold.depth r.sound a) le_rfl)
  obtain ⟨U,H,u,D,R,p,h,P,T,z,q,b⟩ := calendar _ (Nat.zero_le _) ⟨_,e⟩
  have w := b.same (Fold.in_core.mp (Fold.bottom r.sound a))
  have c : Bottom r.sound a A τ f pay y T z q (R.ofAxis (Fold.hub r.sound a)) :=
    ⟨b,w,by rw [w];exact e⟩
  exact Bottom.found r c

theorem Bottom.Worth.linked (w : ∀ a, Bottom.Worth b₀ a (pick a)) (t : Fold.Slot x) :
    Ridge.Linked b₀ t pick :=
  fun a u _ h => ((w a).2 u (Ridge.same_child h)).symm

end NR15.Flag.Ordered
