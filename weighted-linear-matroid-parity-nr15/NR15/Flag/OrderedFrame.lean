import NR15.Flag.OrderedStar
import NR15.Flag.OrderedApply

/-! The priority rule on physical axes is exactly what is needed
on total tuples of local candidates. Hubs persist under every
permitted change from one nonempty arm to a better one. -/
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

include child a₀ paid in
theorem more (x y : ∀ i,U i) (n : Weak r x y) :
    NR15.Root.Flag.Weak h ρ (pins h tip (select seed x)) (pins h tip (select seed y)) := by
  intro j e
  obtain ⟨k,t,z⟩ := Axes.mem.mp e
  have b := (mem_select _ _ _).mp t
  rcases n k.1 with u|u
  · have p := (mem_select seed y k).mpr (b.trans u.symm)
    exact Or.inl (Axes.mem.mpr ⟨_,p,z⟩)
  have q : y k.1 ≠ seed k.1 := fun m => by
    rw [m,← b] at u
    exact u.not_ge ((child k.1).last _ k.2.prop).le
  let l : All seed := ⟨k.1,⟨_,q⟩⟩
  have t' := (a₀.selected (a:=select seed y) l).mpr ((mem_select _ _ _).mpr rfl)
  have eq : h (tip l) = h (tip k) := (a₀.same l k).mpr rfl
  rcases z with rfl|rfl
  · exact Or.inl (Axes.mem.mpr ⟨l,(mem_select _ _ _).mpr rfl,Or.inl eq.symm⟩)
  refine Or.inr ⟨tip l,t',eq,?_⟩
  rw [paid,paid]
  change r k.1 k.2.val < r k.1 (y k.1)
  rwa [b]

include child a₀ paid in
theorem guided (stars : DNS.Spine.Stars (A.table L) h) :
    Guide (NR15.Root.Flag.Realizes (A.table L) h univ (d ∘ L)) h ρ (Wedge.extend L)
      (pins h tip ∘ select seed) (Weak r) (sheet A d stem seed v) :=
  a₀.guide stars ⟨faithful seed,onto seed⟩ (more child a₀ paid)

include child a₀ paid in
theorem lifted (stars : DNS.Spine.Stars (A.table L) h)
    (normal : NR15.Root.Flag.Normal (A.table L) h univ (d ∘ L) ρ w) :
    ∃ src : Index (Wedge.extend L) w → ∀ i,U i,
      (∀ i, pins h tip (select seed (src i)) = (w.get i.val).2) ∧
      Trace F (Weak r) (sheet A d stem seed v) src
        (cols (Wedge.extend L) w) (rank (Wedge.extend L) w) :=
  (guided child a₀ paid stars).traced normal

end TF
end NR15.Flag.Ordered
