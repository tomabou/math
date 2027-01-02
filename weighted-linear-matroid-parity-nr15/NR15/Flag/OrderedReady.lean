import NR15.Flag.OrderedRibbon

/-! A common selection for the principal column on each heavy arm.
Only the order of the side choices is needed. -/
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

def slope (A : Wedge.Form F (N → F)) (d : Dual F (N → F))
    (stem : H → N) (seed : ∀ i,U i) (v : ∀ i,U i → N → F)
    (m : ↥T) (a : SideChoice seed m) :=
  Heavy.slope A d (stem m.val) (used stem (wings seed v m) a)

structure BestSide (A : Wedge.Form F (N → F)) (d : Dual F (N → F))
    (stem : H → N) (seed : ∀ i,U i) (v : ∀ i,U i → N → F)
    (r : ∀ i,U i → ℕ) (m : ↥T) (a : SideChoice seed m) : Prop where
  ok : slope A d stem seed v m a ≠ 0
  top : ∀ b, slope A d stem seed v m b ≠ 0 → b ≠ a →
    sideKey r seed m a < sideKey r seed m b

theorem best_side (r : ∀ i,U i → ℕ)
    (safe : (direct (lights seed m) stem (wings seed v m) d (stem m.val)
      (cores seed v m)).NeutralFree A) :
    ∃ a, BestSide A d stem seed v r m a := by
  obtain ⟨a,h⟩ := safe.possible
  let t := univ.filter (fun b : SideChoice seed m => slope A d stem seed v m b ≠ 0)
  obtain ⟨b,hb,u⟩ := exists_min_image t (sideKey r seed m)
    ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun c g e =>
    (u c (mem_filter.mpr ⟨mem_univ _,g⟩)).lt_of_ne (fun p => e (sideKey_inj p.symm))⟩

variable {l : Legs A d (stem m.val) (lights seed m) stem (wings seed v m)
    (cores seed v m)}
  {V : Submodule F (N → F)} {x : N → F}
  (u : BestSide A d stem seed v r m a)

namespace BestSide
include child u

theorem principal (l : Legs A d (stem m.val) (lights seed m) stem (wings seed v m)
    (cores seed v m)) (i : Pick seed m) :
    slot seed m i a ∈ greedy F (sheet A d stem seed v) (ordered r seed m) := by
  refine (ribbon child A d m).primary l u.ok ?_
  intro b e
  by_contra g
  have q := side_lt.mp e
  exact q.not_ge (u.top b g (fun k => q.ne (congrArg (sideKey r seed m) k))).le

theorem primary_only (simple : Simple l (position seed r m) V i x)
    (n : ¬ special l (position seed r m) V i)
    (p : slot seed m i b ∈ greedy F (sheet A d stem seed v) (ordered r seed m))
    (e : sheet A d stem seed v (slot seed m i b) ∈ V) : b = a :=
  (ribbon child A d m).unique simple n u.ok
    (fun t h q => side_lt.mpr (u.top t h q)) p e

theorem substitute (simple : Simple l (position seed r m) V i x) :
    Leads (before F (sheet A d stem seed v) (ordered r seed m) (slot seed m i a))
      (sheet A d stem seed v (slot seed m i a)) x :=
  (ribbon child A d m).substitute simple u.ok

end BestSide
end NR15.Flag.Ordered
