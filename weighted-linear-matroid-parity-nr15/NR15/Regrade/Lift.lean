import NR15.Regrade.Agree
import NR15.Reed.Apply
import NR15.Tier.NdClean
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

local notation "file₀" => prior n (Shoal.floor d y) x
local notation "mask₀" => hits (Branched.layout τ) old newer
local notation "z₀" => Shoal.floor d y

variable {κ : Replace.Packet F}


structure PartialRead (n d : ℕ) [NeZero n] (z : Cabinet F) (x : Tableau F)
    (mask : Fin n → Prop) (r₀ : Grid F × Grid F) : Prop where
  witness : ∃ (κ : Replace.Packet F) (T : Matrix (Fin n) (Fin n) F),
    Pine.FullRecord n κ (currentPin n z) (piles n z) ∧
    Pine.Separate n κ mask ∧ Reel.Orderly n κ ∧ Handoff.Twin d n T r₀ ∧
    Repair.transport (Reel.uncharged κ mask κ.1) T = readable n x

include v₀
theorem Trip.lift {r₀ : Grid F × Grid F} (w : PartialRead n d z x mask₀ r₀) :
    Handoff.Twin d n (Repair.transport (charged (file₀).2 mask₀) u.matrix) r₀ := by
  obtain ⟨κ₁,T₁,p₀,g₁,a₀,v₁,t₁⟩ := w.witness
  rw [v₀.agree p₀ g₁ a₀] at t₁
  have q : readable n x = Uncut.change u.matrix (Old.basis n (file₀).2 (file₀).2.1) := by
    rw [v₀.prior_basis]; exact v₀.floor.lower.desk.physical
  obtain ⟨_,_,e₀⟩ := v₀.job.ready
  have o := (Shoal.earlier_orderly v₀.file e₀.holds).1
  rwa [← Reed.recover o q t₁]


end NR15.Regrade
