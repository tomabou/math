import NR15.Flag.OrderedDelivery
import NR15.Flag.OrderedBasisTest

/-! Sequence of actual switch locations in local transfer coordinates.
The auxiliary witnesses used to pay for an interval are independent
of the coordinates chosen by the solver. -/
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


structure Route {J : Type} (w : NR15.Root.Flag.Sequence I F)
    (tip : J → I) (ord : J → ℕ) (position : J → Fin w.length) where
  n : ℕ
  entry : ℕ → J
  correction : ℕ → I → F
  coeff : ℕ → F
  present : ∀ i < n, Delivery w (position (entry i)) (tip (entry i)) (correction i) (coeff i)
  sorted : ∀ i, i+1 < n → ord (entry i) < ord (entry (i+1))
  changed : ∀ i, i+1 < n → ¬ Leads (priorSpan w (position (entry (i+1))))
    (correction (i+1)) (correction i)

variable (inj : Function.Injective (Wedge.extend (F:=F) L))
    (z : Route w (tip ∘ big seed m) (position seed r m) (Subtype.val ∘ pos))

def record : Tape l B₁ X R₁ pos where
  n := z.n
  index := z.entry
  correction := Wedge.extend L ∘ z.correction
  coeff := z.coeff
  step := fun i m => delivery a₀ c inj (z.present i m)
  sorted := z.sorted
  changed := fun i m t => z.changed i m ((scales inj _ _ _).mp t)

include a₀ c stars q z inj in
theorem enclosed
    (done : ∀ i < z.n, Finishes (A.table L) h (d ∘ L) w (tip (big seed m (z.entry i))))
    (clear : ∀ i, i+1 < z.n → z.correction i (tip (big seed m (z.entry (i+1)))) = 0)
    (unique : Function.Injective B₁)
    {a width : ℕ} (b : a < z.n)
    (v : B₁ (z.entry (a-1)) < B₁ i)
    (t : B₁ i ≤ B₁ (z.entry a))
    (x : width + 2 ≤ a+1) (y : width + 1 + a ≤ z.n) :
    Nonempty ((q.head i).Enclosed width) := by
  apply (record a₀ c inj z).paying_all q _ _ unique b v t x y
  · intro j m
    exact settles a₀ c stars q _ (done j m)
  intro j m
  exact (point a₀ c _ _).trans (clear j m)

end TF
end NR15.Flag.Ordered

