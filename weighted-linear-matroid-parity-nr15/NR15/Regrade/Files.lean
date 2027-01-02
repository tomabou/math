import NR15.Regrade.Bound
import NR15.Bar.File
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
theorem Trip.file : Bar.File τ (Shoal.floor d y) x d := by
  obtain ⟨_,_,e⟩ := v₀.job.ready
  have a := v₀.floor.lower.showAt
  have b := v₀.floor.lower.desk
  have t : Books z (currentPin n (Shoal.floor d y)) (piles n (Shoal.floor d y)) := by
    rw [a.owner,a.pile]; exact v₀.shown.state.paid
  have o : Bands.Ordered n (Shoal.floor d y) := by
    intro i
    have h := t.order _ (b.roots.fixed i)
    rw [← a.equate e.rows] at h
    exact h
  have shape : ReadShape n d (Shoal.floor d y) x := by
    apply read_shape e.holds
    rw [e.side]
    exact (t.ready a.width a.proper b.roots b.separate).2
  exact ⟨a.width,a.rows,e.bound,a.proper,⟨_,_,b.roots,b.physical⟩,o,b.separate,
    v₀.floor.lower.low.reader,shape,e.twin,b.leaf,b.side⟩

include v₀ in
theorem Trip.books : Books z (currentPin n (Shoal.floor d y)) (piles n (Shoal.floor d y)) := by
  have a := v₀.floor.lower.showAt
  rw [a.owner,a.pile]; exact v₀.shown.state.paid

theorem Result.file {s : Raise.Batch F}
    (q : Result τ A c L l v d old newer labels z x K P R t s solver ν G b₁) :
    Bar.File τ b₁.state (restored s solver b₁) d :=
  Bar.received q.receipt (q.receipt.finished (newer:=newer)).2.2


end NR15.Regrade
