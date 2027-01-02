import NR15.Flag.OrderedRatedGuide
import NR15.Flag.OrderedFrame

/-! The highest changed child contributes a new active arm, which
is enough to dominate any losses in earlier stars. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

variable {m : ↥T} {i : Pick seed m} {a b : SideChoice seed m}

open Module
variable {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} [Fintype H]
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))

namespace TF
open NR15.Root
variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
    {h : I → I} {tip : All seed → I} {L : I → N → F}
    {ρ : I → ℕ} {w : NR15.Root.Flag.Sequence I F}
    (a₀ : Atlas (owner seed) h tip stem (vector seed v) L)
    (paid : ∀ i, ρ (tip i) = priority seed r i)


variable {π : ↥T → ℕ} {ι : I → ℕ}
  (pi : Function.Injective π) (id : ∀ i, ι (tip i) = π i.1)
  (hub : ∀ i, ι (h (tip i)) = π i.1)

include child a₀ paid pi id hub
theorem improved (x y : ∀ i,U i) (g : Wins π r x y) :
    NR15.Root.Flag.Higher h ρ ι (pins h tip (select seed x)) (pins h tip (select seed y)) := by
  obtain ⟨c,d,t⟩ := g
  have high : y c ≠ seed c := by
    intro p
    rw [p] at d
    by_cases v : x c = seed c
    · rw [v] at d; exact d.false
    exact d.not_ge ((child c).last _ v).le
  let top : All seed := ⟨c,⟨_,high⟩⟩
  have chosen := (a₀.selected (a:=select seed y) top).mpr ((mem_select _ _ _).mpr rfl)
  have changed : tip top ∉ pins h tip (select seed x) := by
    intro p
    have u : y c = x c := (mem_select _ _ _).mp ((a₀.selected top).mp p)
    rw [u] at d; exact d.false
  intro j e
  obtain ⟨k,b,z⟩ := Axes.mem.mp e
  have v := (mem_select _ _ _).mp b
  by_cases l : π k.1 < π c
  · refine Or.inr ⟨_,chosen,Or.inr ⟨changed,?_⟩⟩
    rw [id]
    rcases z with rfl|rfl
    · rw [hub]; exact l
    rw [id]; exact l
  have u : y k.1 = x k.1 ∨ r k.1 (x k.1) < r k.1 (y k.1) := by
    rcases (le_of_not_gt l).eq_or_lt with p|p
    · have f := pi p
      subst c
      exact Or.inr d
    exact t _ p
  rcases u with u|u
  · have p := (mem_select seed y k).mpr (v.trans u.symm)
    exact Or.inl (Axes.mem.mpr ⟨_,p,z⟩)
  have q : y k.1 ≠ seed k.1 := fun m => by
    rw [m,← v] at u
    exact u.not_ge ((child k.1).last _ k.2.prop).le
  let a : All seed := ⟨k.1,⟨_,q⟩⟩
  have t' := (a₀.selected (a:=select seed y) a).mpr ((mem_select _ _ _).mpr rfl)
  have eq : h (tip a) = h (tip k) := (a₀.same a k).mpr rfl
  rcases z with rfl|rfl
  · exact Or.inl (Axes.mem.mpr ⟨a,(mem_select _ _ _).mpr rfl,Or.inl eq.symm⟩)
  refine Or.inr ⟨tip a,t',Or.inl ⟨eq.symm,?_⟩⟩
  rw [paid,paid]
  change r k.1 k.2.val < r k.1 (y k.1)
  rwa [v]

end TF
end NR15.Flag.Ordered
