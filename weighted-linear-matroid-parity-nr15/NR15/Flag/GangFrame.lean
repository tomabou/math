import NR15.Flag.GangStart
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


variable [NeZero n]
  {g : Part F n} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {side : EntryData F} {book : Binder F}
  {I : Type} [Fintype I] [DecidableEq I]
  {O : Parent F I n k (mates (Branched.layout e))}
  {D : I → Act F n}

open NR53.Snapshot
local notation "O₀" => NR15.Blank.floor F (mates (Branched.layout e))
local notation "D₀" => NR15.Blank.acts F n
local notation "w₀" => markedCost t.charge X.marks

theorem run (v : Frame e t.array.matrix (w₀) X.dual (O₀) (D₀)
    X.chosen X.live (NR15.Blank.log F n) side 0 h.rows h.N h.H h.a h.b h.H 0 g)
    (o : ∀ i : Fin t.pairs, g.bits ((Branched.layout e).leg (i,false)) = true ↔ i ∈ X.chosen)
    (a : Chart.Recorded t.array.matrix X.chosen ((Branched.layout e).restrict v.config.legs.sub)
      g.z.1.1 L.2.2.2) :
    RunAt h (h.d+1) clocks e t.array.matrix (w₀) X.dual (O₀) (D₀)
      X.chosen X.live (NR15.Blank.log F n) side 0 g deck E L.2.2.2 := by
  refine ⟨⟨by rw [top_width];exact v,.empty (initial F _),
    Nat.zero_le _,fun i => i.elim0⟩,⟨fun i _ => o i,?_⟩,?_⟩
  · intro sub
    rw [NR15.Blank.op]
    exact (Capture.saved_iff (same_board (x:=g.z.1.1) v.ready.ok.values)).mpr a
  intro i x
  exact (NR15.Blank.entire v.config.stock _ x).elim

theorem small (q : g.bits = rowBits n h.rows) :
    Fintype.card {i : Fin n // g.bits i = true} ≤ h.rows := by
  let f : {i : Fin n // g.bits i = true} → Fin h.rows :=
    fun i => ⟨i.val.val,by
      have b := i.property
      replace b := (congrFun q i.val).symm.trans b
      exact of_decide_eq_true b⟩
  have v : Function.Injective f := by
    intro i j e
    exact Subtype.ext (Fin.ext (congrArg (Fin.val (n:=h.rows)) e))
  exact (Fintype.card_le_of_injective f v).trans_eq (Fintype.card_fin _)

end NR15.Stairs.Gangway

