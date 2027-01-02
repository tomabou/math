import NR15.Regrade.Start
import NR15.Sail.Area
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Regrade

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR15.Shoal
variable {T cap e f : ℕ} {b₁ b₀ : Bank.New F n}
  {book : Mem Chain.Strip} {Z₀ Z₁ : Chain.Desk F} {δ μ : ℝ}
set_option quotPrecheck false

variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K
local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels

include v₀ in
theorem Trip.area (w : Mouth.mass P (Set.univ : Set (Fin n)) ≤ P.1.1^2)
    (v₁ : 2 * P.1.1 * R ≤ 16 * P.2.2) : 2*t ≤ 16*P.1.1 := by
  have u : P.2.2 * t ≤ Mouth.mass P (Set.univ : Set (Fin n)) * R := Sail.duration v₀.map
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.2.2 by have := v₀.size.floor; omega)
  calc
    _ = 2*(P.2.2*t) := by ring
    _ ≤ 2*(P.1.1^2*R) := Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_right _ w))
    _ = P.1.1*(2*P.1.1*R) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left P.1.1 v₁).trans_eq (by ring)

include v₀ in
theorem Trip.tall : Meter.tall P R (Ridge.deck n (Shoal.floor d y)) := by
  have l := v₀.floor.lower.showAt
  have d : Ridge.deck n (Shoal.floor d y) = Meter.system u := by
    unfold Ridge.deck Meter.system
    rw [l.owner,l.pile]
  rw [d]
  intro i
  exact (Nat.le_add_left _ _).trans (v₀.shown.state.room i)


end NR15.Regrade
