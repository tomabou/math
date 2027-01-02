import NR15.Flag.OrderedFinish
import NR15.Flag.OrderedPriorSpan

/-! One active correction in local coordinates. The solver need
only provide a row agreeing with the two-term form up to prior
columns. -/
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

variable {l : Legs A d (stem m.val) (lights seed m) stem (wings seed v m) (cores seed v m)}
    (c : Coordinate l)

variable {src : Index (Wedge.extend L) w → ∀ i,U i}
  (stars : DNS.Spine.Stars (A.table L) h)
  (normal : NR15.Root.Flag.Normal (A.table L) h univ (d ∘ L) ρ w)
  (sm : ∀ i, pins h tip (select seed (src i)) = (w.get i.val).2)
  (tr : Trace F (Weak r) (sheet A d stem seed v) src
    (cols (Wedge.extend L) w) (rank (Wedge.extend L) w))
  {s : N → ℤ} {E G : Set N} {paint : Pick seed m → ℤ}
  (g : Certified l s E G paint)

local notation "Z" => Index (Wedge.extend L) w
local notation "X" => cols (Wedge.extend L) w
local notation "R₁" => rank (Wedge.extend L) w

local notation "B₁" => position seed r m
local notation "Trial" => sheet A d stem seed v
variable {pos : Pick seed m → Index (Wedge.extend L) w} {ss : Pick seed m → SideChoice seed m}
    (q : Focused l (position seed r m) (sheet A d stem seed v) (slot seed m) (Weak r) src
      (cols (Wedge.extend L) w) (rank (Wedge.extend L) w) pos ss)


structure Delivery (w : NR15.Root.Flag.Sequence I F) (p : Fin w.length) (i : I)
    (x : I → F) (a : F) : Prop where
  nonzero : a ≠ 0
  clear : x i = 0
  visible : x ∉ priorSpan w p
  row : Leads (priorSpan w p) (w.get p).1 (axis F i + a • x)

variable (inj : Function.Injective (Wedge.extend (F:=F) L))

include inj c a₀ in
theorem delivery {x : I → F} {a : F} {p : Z}
    (b : Delivery w p.val (tip (big seed m i)) x a) :
    Adjustment l i (high F X R₁ p) (X p) (Wedge.extend L x) a := by
  refine ⟨b.nonzero,(point a₀ c _ _).trans b.clear,
    mt (antecedent inj p x).mp b.visible,?_⟩
  have y := (scales inj p _ _).mpr b.row
  rw [map_add,extend_axis,a₀.vector,map_smul] at y
  exact y

end TF
end NR15.Flag.Ordered

