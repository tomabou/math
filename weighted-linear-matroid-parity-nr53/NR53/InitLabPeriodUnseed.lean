import NR53.InitLabPeriodReentry
import NR53.InitLabPeriodStripPay

/-! Removing the inserted marker from a newly restored stack recovers its original array exactly, including the unused suffix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}

namespace Bound

theorem replay_push (g : Pile F) (l j : ℕ) (w : F) (a : Front.Data F) (i d : ℕ) (h : d ≤ g.2.1) :
    replayUpper i (d+1) (Pile.add g l j w a i) =
      Pile.add (replayUpper i d g) l j w a i := by
  rw [over_succ,← over_same i d (Pile.previous g l j w a i) h,Pile.top_add]
  rfl

theorem unseed (i b t d : ℕ) (g : Pile F) :
    replayUpper i d (seedPath i b t d g) = replayUpper i d g := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    rw [seedPath_succ,replay_push _ _ _ _ _ _ _ (by rw [seedPath_height];omega),
      ih,over_succ]

theorem replay_cell (x : Refill.File F) (i k : ℕ) :
    replayUpper i (x.cell i k).2.2.2.1 (x.cell i k).2.2 = (x.cell i k).2.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show x.cell i (k+1) = x.write i k (x.cell i k) from rfl]
    unfold File.write
    dsimp only
    split
    · rw [show (Pile.add (x.cell i k).2.2 _ _ _ _ i).2.1 = (x.cell i k).2.2.2.1+1 from rfl,
        replay_push _ _ _ _ _ _ _ le_rfl,ih]
    exact ih

theorem clipped_cell (mask : Mem Bool) (ρ len : Mem ℕ) (x : Refill.File F) (i k : ℕ) :
    clipped i (mask i) (anchor mask ρ len i (x.cell i k).2.2) = (x.cell i k).2.2 := by
  unfold anchor clipped
  split
  · rw [seedPath_height,Nat.add_sub_cancel,unseed,replay_cell]
  rfl

theorem Reentry.strip (z₀ : Reentry F) :
    z₀.stock.strip z₀.restored = Branched.start z₀.depot 0 := by
  refine Prod.ext rfl ?_
  funext i
  let y := z₀.file
  change tab (blankPile F) y.width (fun j => clipped j (z₀.hidden j)
    (renewPiles y.width y z₀.hidden z₀.lengths j)) i = y.towers i
  by_cases a : i < y.width
  · rw [tab_in _ _ a,renewPiles,tab_in _ _ a,File.towers,tab_in _ _ a,File.line,tab_in _ _ a]
    exact clipped_cell _ _ _ _ _ _
  rw [tab_out _ _ (le_of_not_gt a),File.towers,tab_out _ _ (le_of_not_gt a)]

end Bound

end NR53.Branched.Rescan.Period
