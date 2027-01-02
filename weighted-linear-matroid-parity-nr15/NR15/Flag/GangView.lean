import NR15.Flag.GangArrive
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


open NR53.Substitute.Pool NR53.Snapshot

def actualSet (r : ℕ) (y : Bunch F) (L : Port.Book F) :=
  tab false r fun i => L.1.2 i && y.1.1.1.board.2.1 (y.1.2.2.1.2.2 i)

def rebook (r : ℕ) (y : Bunch F) (L : Port.Book F) (x o : Mem Bool) (D : Chart.Marks F) :
    Port.Book F :=
  ((x,actualSet r y L),L.2.1,o,D)

variable {x o : Mem Bool} {D : Chart.Marks F}
  [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}

theorem actualSet_correct
    (v : Crew h i clocks e t.array.matrix (markedCost t.charge X.marks)
      X.dual X.chosen X.live y D)
    (lo : X.live ⊆ chosen t.rows L.1.2)
    (hi : chosen t.rows L.1.2 ⊆ S₀) :
    chosen t.rows (actualSet t.rows y L) = X.live := by
  obtain ⟨I,i₁,i₂,k,O,A,book,side,j,g,eq,v⟩ := v
  ext j
  rw [chosen_iff,actualSet,tab_in _ _ j.isLt,Bool.and_eq_true,← chosen_iff]
  by_cases j₀ : j ∈ chosen t.rows L.1.2
  · rw [and_iff_right j₀,eq]
    let w : ↥S₀ := ⟨j,hi j₀⟩
    change g.z.board.2.1 (side.1.2.2 w.val.val) = true ↔ w.val ∈ X.live
    rw [v.work.live.given.names.one w,v.work.live.ready.ok.values.color]
    exact v.work.live.config.legs.color w
  exact iff_of_false (fun a => j₀ a.1) (fun a => j₀ (lo a))

theorem rebook_correct
    (v : Crew h i clocks e t.array.matrix (markedCost t.charge X.marks)
      X.dual X.chosen X.live y D)
    (lo : X.live ⊆ chosen t.rows L.1.2)
    (hi : chosen t.rows L.1.2 ⊆ S₀)
    (hx : chosen t.pairs x = X.chosen) (ho : chosen t.pairs o = X.marks)
    (d : (Port.view t L).dual = X.dual)
    (m : (Port.view t L).vertices = X.vertices) :
    Port.view t (rebook t.rows y L x o D) = X := by
  have a := actualSet_correct v lo hi
  change (⟨chosen _ x,chosen _ (actualSet t.rows y L),chosen _ o,
    (Port.view t L).dual,(Port.view t L).vertices⟩ : t.Snapshot) = _
  rw [hx,a,ho,d,m]

end NR15.Stairs.Gangway

