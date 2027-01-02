import NR53.GuillemotProgram
import NR53.UncutRotate
import NR53.ArchivePacket
import NR53.DawnLive

/-! Maintain the auxiliary row by two sparse shears. Each stage reads only the previous version so overlapping addresses do not change the intended algebra. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Archive.Wide Initial
variable {pops pins : Mem ℕ} {d roots : Ids} {mask : Mem Bool}
  {B : Basket} {s : Archive.Wide.Seed F}
  {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {a₁ : Filing} {raw : Mem (Pile F)}
variable {a₂ : Filing} {g₀ : Reserve.Shelf} {h₀ : Mem (Pile F)}
  {I : Type*} {T : I → ℝ} {Y : Type}
variable {r₂ r₃ : Mem F} {p₆ : Mem ℕ}

def inputRowAt (n : ℕ) (z : Mem F) := tab 0 n z

def stepUp (pins : Mem ℕ) (a : Shears F) (z : Mem F) :=
  overWrite z (fun i => z i + (0-a.1 i)*z (pins i)) a.2.1

def stepDown (pins : Mem ℕ) (h : Mem (Pile F)) (d : Ids) (z : Mem F) :=
  overWrite z (fun i => z i + (Pile.top (h i)).2.2.1*z (pins i)) d

def replayRow (pins : Mem ℕ) (a : Shears F) (h : Mem (Pile F)) (d : Ids) (z : Mem F) :=
  stepDown pins h d (stepUp pins a z)

def HoldsRow (_w : Look R x P) (z : Mem F) := z = inputRowAt n x.1.1.1.1.2.2.2

theorem HoldsRow.entry (q : HoldsRow w r₁) (i : Fin n) : r₁ i.val = D.c i := by
  rw [show r₁ = _ from q,inputRowAt,tab_in _ _ i.isLt]
  exact w.state.root.data.input i

theorem stepUp_at (a : Filed w.guide.stage.pin a₁) (e : ShearsFor w u₆)
    (q : HoldsRow w r₁) (i : Fin n) :
    stepUp a₁.1 u₆ r₁ i.val = w.guide.pullRow D.c i := by
  rw [stepUp,overWrite_read,← pull_source w,q.entry i]
  split
  · rw [e.1 i,a.key i,q.entry]
    rfl
  next v =>
    have k : w.guide.coeff i = 0 := by
      by_contra l
      exact v ((e.2.has i).mpr (mem_filter.mpr ⟨mem_univ _,l⟩))
    simp [closing,k]

theorem stepDown_at (a : Filed w.guide.stage.pin a₁) (e : ReadsCoeff w raw)
    (g : Releases w d) (q : ∀ i : Fin n, r₁ i.val = w.guide.pullRow D.c i) (i : Fin n) :
    stepDown a₁.1 raw d r₁ i.val = w.peel.family.c i := by
  change _ = w.peel.ray (w.guide.pullRow D.c) i
  rw [stepDown,overWrite_read,w.peel.ray_at,q i]
  split
  next h =>
    rw [e i (g.opens i h),a.key i,q]
    rfl
  next h => simp [(g.quiet h).2]

end NR53.Front.Look.ScanEnv
