import NR15.Regrade.Files
import NR15.Bar.Make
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


variable {b' R' : ℕ}

include v₀ in
theorem Trip.read (e : P = Root.High.weight N R' d b') (i : 0 < N)
    (h : Bar.Room n d b' R j₀ H) (g : Bar.Count n j₀ 0 z) (f : runsReady (deposit z)) :
    Bar.PaidRead n d j₀ H 0 (Shoal.floor d y) x := by
  obtain ⟨_,_,u⟩ := v₀.job.ready
  have a := v₀.file
  have k := Bar.prior_count v₀.books u.proper a.proper u.width a.width f a.reader.ready g
  exact a.paid u.holds h k (e ▸ v₀.tall) i

include v₀ in
theorem Trip.reread (e : P = Root.High.weight N R' d b') (i : 0 < N)
    (h : Bar.Room n d b' R j₀ H) (a : N ≤ j₀)
    (w : Mouth.mass P (Set.univ : Set (Fin n)) ≤ P.1.1^2)
    (v₁ : 2 * P.1.1 * R ≤ 16 * P.2.2)
    (q : Result τ A c L l v d old newer labels z x K P R t s₀ solver ν G b₁) :
    Bar.PaidRead n d j₀ H (2*t) b₁.state (restored s₀ solver b₁) := by
  have z := q.file
  have r := v₀.area w v₁
  have n₀ : P.1.1 = N := by rw [e]; rfl
  have m := Bar.end_count q.receipt.measured z.width z.reader.ready h.wide (by omega)
  exact z.paid q.receipt.holds h m (e ▸ q.tall) i

end NR15.Regrade
