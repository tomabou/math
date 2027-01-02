import NR15.Flag.FloodBoost
import NR15.Flag.FloodLift
import NR15.Flag.RibbonDisplay
/-! Old arms use the same clipped pivot as the physical columns.
New arms are pairs of the final physical columns. -/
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
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

namespace Flood
open Pale

local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub b₀ a)
local notation "base₀" => (Level.cell x bot₀ hub₀)
local notation "all₀" => (Level.cell x top₀ hub₀)
local notation "ink₀" => (W hub₀)
variable (ws : Physical x s (Fold.bot a) (Fold.hub b₀ a) W)


variable {d₀ D₀ : Ledger F N L} {X : Fin d₀.n → Fin N → F}
    (v : Under x (Fold.bot a) (Fold.hub b₀ a) s d₀ X)
    (orig : AtCell x Y s (Fold.bot a) (Fold.hub b₀ a) d₀)
    {z₀ : Batch.Input F} {src : ℕ → L} (bill : Batch.Shape d₀ D₀ z₀ src)


def oldArm (b : Level.Sound N x) (a : Fold.Slot x) (W : Fin N → Fin N → F)
    (d : Ledger F N L) (X : Fin d.n → Fin N → F) (j : Fin d.n) :=
  drift x (Fold.top a) (Fold.bot a) (Fold.hub b a) (W (Fold.hub b a)) (d.price j) (X j)

def fore (b : Level.Sound N x) (a : Fold.Slot x) (W : Fin N → Fin N → F)
    (X : Fin d₀.n → Fin N → F) (bill : Batch.Shape d₀ D₀ z₀ src) (i : Fin D₀.n) :=
  if h : i.val < Batch.width z₀ then Wedge.extend (boost b a W) (D₀.column i)
  else
    let q := Bundle.Fringe.Shape.size bill
    oldArm b a W d₀ X ⟨i.val - Batch.width z₀,by omega⟩

local notation "arm₀" => (oldArm b₀ a W d₀ X)
local notation "dest₀" => (fore b₀ a W X bill)

theorem fore_new (i : Fin D₀.n) (w : i.val < Batch.width z₀) :
    dest₀ i = Wedge.extend (boost b₀ a W) (D₀.column i) := by
  rw [fore,dite_eq_left w]

theorem fore_old (i : Fin D₀.n) (j : Fin d₀.n) (w : i.val = Batch.width z₀ + j.val) :
    dest₀ i = arm₀ j := by
  rw [fore,dite_eq_right (show ¬ i.val < Batch.width z₀ by omega)]
  exact congrArg arm₀ (Fin.ext (by dsimp; omega))

include v ws

theorem location (i : Fin d₀.n) : ∀ j, arm₀ i j ≠ 0 → j ∈ base₀ :=
  drift_loc (Fold.in_core.mp (Fold.bottom b₀ a)) (v.loc i) (main ws).inside

include o sum walk

theorem old_read (i : Fin d₀.n) :
    E top₀ (arm₀ i) = E bot₀ (X i) - debit x top₀ bot₀ hub₀ (d₀.price i) (X i) • E bot₀ ink₀ :=
  drift_pull (Travel.body o sum walk (Fold.bottom b₀ a)) (trajectory o sum walk v i)
    (old o sum walk ws (Fold.bottom _ _)) (main ws).grade

theorem old_shade (i : Fin d₀.n) : solid s (d₀.tint i) (arm₀ i) :=
  drift_color (trajectory o sum walk v i) (v.price _) (v.tint _)
    (old o sum walk ws (Fold.bottom _ _)) (main ws).grade (main ws).shade

include orig
theorem old_price (i : Fin d₀.n) :
    Below (wageOn N x top₀)
      (priceInside d₀ i (wageOn N x bot₀ hub₀) (wageOn N x top₀ hub₀))
      (arm₀ i) (d₀.column i) :=
  drift_price (trajectory o sum walk v i) (v.price i) (orig.valid.pack.free (some i)) (v.tint _)
    (old o sum walk ws (Fold.bottom _ _)) (main ws).grade

theorem projected :
    Edge x top₀ bot₀ hub₀ d₀ (wageOn N x bot₀ hub₀) (E top₀ ∘ arm₀) E :=
  fun i => ⟨arm₀ i,location ws v i,(old_price o sum walk ws v orig i).relax _,rfl⟩

theorem remains (l : Batch.seat z₀ = wageOn N x bot₀ hub₀)
    (r : Batch.exitPrice z₀ = wageOn N x top₀ hub₀)
    (h : AtCell x Y s top₀ hub₀ D₀) :
    Under x top₀ hub₀ s D₀ dest₀ := by
  have fresh := (put o sum walk ws).under h
  constructor
  · intro i j
    rcases Bundle.Fringe.Shape.locate bill i with m|⟨l,m⟩
    · rw [fore_new bill _ m]
      exact fresh.loc _ _
    rw [fore_old bill _ _ m]
    exact fun h => stays (location ws v _ _ h)
  · intro i
    rcases Bundle.Fringe.Shape.locate bill i with m|⟨l,m⟩
    · rw [fore_new bill _ m]
      exact fresh.tint _
    rw [fore_old bill _ _ m,(Bundle.Fringe.Shape.right bill _ _ m).2.2.1]
    exact old_shade o sum walk ws v _
  intro i
  rcases Bundle.Fringe.Shape.locate bill i with m|⟨j,m⟩
  · rw [fore_new bill _ m]
    exact fresh.price _
  rw [fore_old bill _ _ m,(Bundle.Fringe.Shape.right bill _ _ m).1,
    (Bundle.Fringe.Shape.right bill _ _ m).2.2.2,l,r]
  exact old_price o sum walk ws v orig _

end Flood
end NR15.Flag.Ordered

