import NR15.Flag.BrineAct
import NR15.Flag.FloodAccept
/-! Reading an entering coordinate against the transformed
active arm in the actual pale semantics. -/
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



open Aux Aux.Crossing Bundle

variable {B₀ : Wedge.Form F (Fin N → F)} {E₀ : Pullback F N}
    (pass : Pale.Walk x A τ f pay s Y B₀ E₀)
    {trial : Brine.Data F} {G : Grid F} {M₁ : Mem ℕ}
    {P₀ Q₁ : Mix.Reg F N} {I : Ids}
    (sheet : Mix.Covers B₀.val P₀ Q₁ G)
    (rows₀ : Fold.Names I (Fold.Body b₀ a \ Fold.Core b₀ a))
    (read : ∀ i ∈ Fold.Body b₀ a \ Fold.Core b₀ a,
      P₀ false (M₁ i.val) (E₀ (Fold.gate b₀ a i) (axis F i)))
    (src₀ : Stores d₀ trial.1.1)
    (columns : ∀ i, d₀.tint i = 1 → Q₁ true (Bundle.name trial.1.1 i.val) (E₀ (Fold.bot a) (X i)))
    (tip : s (Fold.hub b₀ a) = 1 →
      Q₁ true (M₁ (Fold.hub b₀ a).val) (E₀ (Fold.bot a) (W (Fold.hub b₀ a))))
    (right : trial.1.2 = cap x (Fold.top a) (Fold.bot a) (Fold.hub b₀ a))
    (prices : ∀ i : Fin d₀.n, trial.2 (Bundle.name trial.1.1 i.val) =
      probe x (Fold.top a) (Fold.bot a) (Fold.hub b₀ a) (X i))
local notation "job₀" => (((I,M₁,M₁ (Fin.val hub₀)),trial,G) : Brine.Ticket F)
local notation "adjust₀" => (oldArm b₀ a W d₀ X)

include src₀ right prices
theorem debit_lookup (l : Fin d₀.n) :
    Brine.debitAt trial l.val = debit x top₀ bot₀ hub₀ (d₀.price l) (X l) := by
  rw [Brine.debitAt,prices,right,← src₀.price l]
  rfl

theorem coefficient_lookup (l : Fin d₀.n) :
    Brine.coefficient trial l.val = debit x top₀ bot₀ hub₀ (d₀.price l) (X l) := by
  rw [Brine.coefficient,tab_in _ _ (l.isLt.trans_eq src₀.len.symm)]
  exact debit_lookup src₀ right prices l

include o sum pass v tip in
theorem paid_tip (l : Fin d₀.n) (e : d₀.tint l = 1)
    (h : Brine.debitAt trial l.val ≠ 0) :
    Q₁ true (M₁ (Fin.val hub₀)) (E₀ bot₀ ink₀) := by
  rw [debit_lookup src₀ right prices l,debit] at h
  split at h
  · exact tip ((Pale.paid (trajectory o sum pass v l) (v.price l) (v.tint _) h).2.trans e)
  exact (h rfl).elim

include o sum pass v tip ws read sheet columns rows₀
theorem reads_dark (l : Fin d₀.n) (e : d₀.tint l = 1)
    (f : i ∈ Fold.Body b₀ a \ Fold.Core b₀ a) :
    Brine.table job₀ i.val (Bundle.name trial.1.1 l.val) =
      B₀.val (E₀ top₀ (adjust₀ l)) (E₀ (Fold.gate b₀ a i) (axis F i)) := by
  have m : i.val ∈ Numerical.Tile.names I := by
    change i.val ∈ NR15.Root.DNS.RangeCheck.support I
    rw [rows₀.1]
    exact mem_image.mpr ⟨_,f,rfl⟩
  have g : Bundle.black trial.1.1 l.val = true := by
    have p := src₀.color l
    by_contra h
    simp [TF.tone,h,e] at p
  rw [old_read o sum pass ws v,← debit_lookup src₀ right prices l]
  exact Brine.observe (l.isLt.trans_eq src₀.len.symm) g src₀.unique m sheet (read _ f)
    (columns l e) (paid_tip o sum v pass src₀ tip right prices l e)

end Flood
end NR15.Flag.Ordered
