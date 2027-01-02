import NR53.LapwingFreightData
import NR53.InitLabPeriodChosenDecision

/-! Every exit, including expiration without an exchange, stores the actual postorder arrays and answer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Shipment
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool

open NR53.Branched.Rescan.Period.Bound Restitch
open Projection

variable {K N₀ : ℕ} {slots : Slim.Start F}

variable {I : Type*} {a₀ : I → Settings} {z₀ : I → State F} {s₀ : I → Slim.Start F}
  {N₁ : I → ℕ} {v₀ : I → Ledger.Log F} {y₀ : I → Reentry F}
  {v : Ledger.Log F} {y : Reentry F} {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Hidden Blocks
variable {solver : Code F (Blocks.Task F) IDs} {c₁ : ℕ}

abbrev Receipt (F : Type) := Ledger.Log F × Reentry F × Answer

def finalFields (u : Turn.Proposal F) : Receipt F :=
  let v := u.1.1.1.2.2
  let kit := u.2.1.1
  let params := u.2.2.2.1
  let fw := v.2.2.2.2.2
  let dim := ((kit.2.1.1.1.2,params.1),params.2.2.2.1^2,kit.1.1)
  (v.2.1,(fw.2.1,dim,fw.2.2),v.2.2.2.1)

def contents (r : Reversal F) : Receipt F := (r.book.run,r.next,r.answer)

theorem fixed_fields : Fixed F (finalFields (F:=F)) := by
  have u := Fixed.var (F:=F) (X:=Turn.Proposal F)
  have v := u.fst.fst.fst.snd.snd
  have kit := u.snd.fst.fst
  have params := u.snd.snd.snd.fst
  have fw := v.snd.snd.snd.snd.snd
  have dim := (kit.snd.fst.fst.fst.snd.pair params.fst).pair
    ((params.snd.snd.snd.fst.seq (Interval.fixed_power 2)).pair kit.fst.fst)
  exact v.snd.fst.pair ((fw.snd.fst.pair (dim.pair fw.snd.snd)).pair v.snd.snd.snd.fst)

theorem end_material {x : Turn F} {f : Mem ℕ} {w : ℕ} {p : Bool}
    (h : x.proceedWith machine f w p = false) :
    let r := x.runChosen f w
    r.material machine (r.within && p) = true := by
  intro r
  by_cases b : r.drop machine = true
  · simp [Turn.material,b]
  have u : (r.within && p) = false :=
    (Turn.proceeding_idle (Bool.eq_false_iff.mpr b)).symm.trans h
  rw [u]
  rfl

theorem final_fields {x : Turn F} {f : Mem ℕ} {w : ℕ} {p : Bool}
    (h : x.proceedWith machine f w p = false) :
    finalFields (x.report machine f w p) = contents ((x.runChosen f w).reversal machine) := by
  have m := end_material h
  simp only [finalFields,Turn.report,Turn.reroute,Turn.laterIssue,m,ite_true]
  rfl

end NR53.Branched.Rescan.Period.Shipment
