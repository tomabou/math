import NR53.InitLabPeriodStripPay
import NR53.UncutThin
import NR53.InitLabPeriodNormalize
import NR53.TieLabObserveLeaves

/-! Only the per-axis fields of the upper postorder are needed by the projection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}

open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
   {α₀ : ℕ} {r : Fin n → Bool}

theorem replay_thin (i d : ℕ) (h : Pile F) :
    replayUpper i d (Uncut.thinPile h) = Uncut.thinPile (replayUpper i d h) := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [over_succ,over_succ,show Pile.pop (Uncut.thinPile h) = Uncut.thinPile (Pile.pop h)
      from rfl,ih,← Uncut.thin_add]
    rfl

theorem clip_thin (i : ℕ) (b : Bool) (h : Pile F) :
    clipped i b (Uncut.thinPile h) = Uncut.thinPile (clipped i b h) := by
  cases b
  · rfl
  exact replay_thin .. 

theorem Stock.strip_thin (c : Stock F) (z : Cabinet F) :
    c.strip (Uncut.thin z) = Uncut.thin (c.strip z) := by
  refine Prod.ext rfl ?_
  funext i
  by_cases w : i < c.1.1.1
  · change tab _ _ _ _ = Uncut.thinPile (tab _ _ _ _)
    rw [tab_in _ _ w,tab_in _ _ w]
    exact clip_thin ..
  change tab _ _ _ _ = Uncut.thinPile (tab _ _ _ _)
  rw [tab_out _ _ (le_of_not_gt w),tab_out _ _ (le_of_not_gt w)]
  rfl

end NR53.Branched.Rescan.Period
