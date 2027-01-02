import NR15.Tier.NgMotion
import NR15.Tier.QeApply
import NR15.Tier.QfScope
import NR15.Tier.QgSource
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
local notation "incoming₀" => Middle.incoming n (Shoal.floor d y) x

namespace Trip
include v₀

theorem probe (iss : Issuer F) (h : HotSolves solver)
    (al : Alike (prior n (Shoal.floor d y) x).2 (s₀).tape
      (hits (Branched.layout τ) old newer)) :
    Shoal.Probe (Review.hot_output solver (s₀).run).2.2
      (Review.woven incoming₀ solver (s₀).run) H G D := by
  obtain ⟨_,_,e⟩ := v₀.job.ready
  exact v₀.floor.probe v₀.file e.holds e.observe iss h v₀.prior_basis al

theorem shots (iss : Issuer F) (h : HotSolves solver)
    (al : Alike (prior n (Shoal.floor d y) x).2 (s₀).tape
      (hits (Branched.layout τ) old newer)) :
    Review.Shots (6*H*n) (Review.woven incoming₀ solver (s₀).run) :=
  (v₀.probe iss h al).sizes

theorem send (iss : Issuer F) (h : HotSolves solver)
    (al : Alike (prior n (Shoal.floor d y) x).2 (s₀).tape
      (hits (Branched.layout τ) old newer))
    {ξ : ℕ → Fin n → F} (g : Mouth.Lists V n T ξ) :
    Mouth.Lists (Transmit.send solver s₀ incoming₀ T V) n T (Bank.Signals D ξ) :=
  Transmit.trials_correct (v₀.probe iss h al) g

end Trip
end NR15.Regrade

