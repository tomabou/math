import NR15.Flag.OrderedJoin

/-! Flatten all nonunit child entries into a deck. The heavy child
can be any child in the list, with no special numbering assumptions. -/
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

abbrev Pick (seed : ∀ i,U i) (i : ↥T) := {y : U i // y ≠ seed i}
abbrev All (seed : ∀ i,U i) := Σ i, Pick seed i
def owner (seed : ∀ i,U i) (k : All seed) := k.1.val
def vector (seed : ∀ i,U i) (v : ∀ i,U i → N → F) (k : All seed) := v k.1 k.2.val
def priority (seed : ∀ i,U i) (r : ∀ i,U i → ℕ) (k : All seed) := r k.1 k.2.val

variable (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))

include child in
theorem deck : Deck Q T (owner seed) stem (vector seed v) := by
  refine ⟨fun k => k.1.prop,fun k => (child k.1).free _,?_,?_⟩
  · intro m t B y x
    let i : ↥T := ⟨m,t⟩
    apply Submodule.span_mono _ ((child i).columns x)
    rintro _ ⟨a,h,rfl⟩
    exact ⟨⟨i,⟨a,h⟩⟩,rfl,rfl⟩
  exact fun k => (child k.1).original k.2.prop

def big (seed : ∀ i,U i) (m : ↥T) (i : Pick seed m) : All seed := ⟨m,i⟩

abbrev Side (seed : ∀ i,U i) (m : ↥T) := {k : All seed // k.1 ≠ m}

def small (seed : ∀ i,U i) (m : ↥T) : Side seed m → All seed := Subtype.val

theorem split (seed : ∀ i,U i) (m : ↥T) :
    Heavy.Split (owner seed) m.val (small seed m) (big seed m) := by
  refine ⟨fun i k => i.prop (Subtype.ext k),fun _ => rfl,Subtype.val_injective,?_⟩
  rintro ⟨i,y⟩
  by_cases e : i = m
  · subst i
    exact Or.inr ⟨y,rfl⟩
  exact Or.inl ⟨⟨⟨_,_⟩,e⟩,rfl⟩

include child in
theorem big_indep (m : ↥T) :
    LinearIndependent F (vector seed v ∘ big seed m) :=
  (child m).subindep (a:=fun i : Pick seed m => i.val)
    Subtype.val_injective (fun i => i.prop)

include child in
theorem big_order (m : ↥T) :
    Function.Injective (priority seed r ∘ big seed m) :=
  fun _ _ e => Subtype.ext ((child m).order e)

end NR15.Flag.Ordered
