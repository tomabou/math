import NR15.Tier.NfTrip
import NR15.Tier.MfRun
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

open NR15.Reel NR53.Branched.Refill

namespace Trip
include v₀
theorem ledger (iss : Issuer F) (h : HotSolves solver)
    (al : Alike (prior n (Shoal.floor d y) x).2 (s₀).tape
      (hits (Branched.layout τ) old newer)) :
    Review.Sizes (W * (148 * ((s₀).changed p).card)) (H * (148 * ((s₀).changed p).card))
      (Review.archiveAll solver (s₀).run) := by
  obtain ⟨_,_,g⟩ := v₀.corrected iss h al
  exact g.size

theorem center (iss : Issuer F) (h : HotSolves solver)
    (al : Alike (prior n (Shoal.floor d y) x).2 (s₀).tape
      (hits (Branched.layout τ) old newer)) :
    let μ := hits (Branched.layout τ) old newer
    let W₁ := charged (prior n (Shoal.floor d y) x).2 μ
    let W₂ := charged (out₀).2.1 μ
    ∃ D₀, D = W₂⁻¹ * D₀ * W₁ ∧ IsUnit W₁ ∧ IsUnit W₂ ∧ IsUnit D₀ ∧
      ∀ (K' : Matrix (Fin n) (Fin n) F) U, Handoff.Twin d n K' U →
        Handoff.Twin d n (transport D₀ K') (Transmit.move solver s₀ U) := by
  obtain ⟨M,N,p⟩ := v₀.corrected iss h al
  refine ⟨Transmit.center M N G,?_,p.oldW,p.newW,?_,fun _ _ e => p.center.apply e⟩
  · rw [p.action,Matrix.mul_inv_rev,Transmit.center]
    simp only [Matrix.mul_assoc]
  have u₁ := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det N
    ((Matrix.isUnit_iff_isUnit_det _).mp p.newV))
  exact (u₁.mul v₀.floor.update.move.unit).mul p.oldV

end Trip
end NR15.Regrade
