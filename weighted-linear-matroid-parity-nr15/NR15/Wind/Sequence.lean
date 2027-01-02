import NR15.Wind.Timeline
import NR15.Wind.Origin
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
open NR53.Branched.Refill NR15.Cedar

set_option quotPrecheck false

variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K
local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels

include v₀ in
set_option maxHeartbeats 1200000 in
theorem Trip.earlier (iss : Issuer F) (h : HotSolves solver) :
    ∀ k < out₀.2.1.1, Pine.Earlier n out₀.2.1 (Old.area n out₀.2.1 k) out₀.2.1.1 := by
  obtain ⟨_,_,a⟩ := v₀.job.ready
  obtain ⟨α,q,A₀,B₀,g,_⟩ := v₀.floor.lower.low.board
  have t := g.prepared a.observe v₀.floor.lower.low.small
  have e := v₀.file
  have v₁ := first_rows (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have f := raised_colors (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have w := raised_normal e a.holds g
  have d₁ := tinted (H:=H) (v:=v) (old:=old) (newer:=newer) e
  obtain ⟨_,_,_,_,_,p,l,_⟩ := (v₀.witness iss h).overlap
  have y := Cedar.legal p l
  exact t.timeline iss v₁ h f w d₁ (increase g) y

end NR15.Regrade
