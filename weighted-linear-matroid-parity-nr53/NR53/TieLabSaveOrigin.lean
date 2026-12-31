import NR53.TieLabLaneCommonPrice
import NR53.TieLabLaneAlgorithm

/-! A prefix witness from the phase opening, independent of the current control state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}

structure Opened (x : Launch.Task F) (c : Fin x.1.pairs → ℤ)
    (X : Snapshot x.1.rows x.1.pairs x.2.1) : Prop where
  paid : ∃ (K : Selection x.1.pairs) (W : Snapshot x.1.rows x.1.pairs x.2.1) (b : NR53.Counts),
    Completed x.1.matrix K ∅ ∧ Prefix x.1.matrix c W X b ∧
    4*NR53.cost c K ≤ W.amount c + 12*x.1.rows ∧ W.marks = ∅ ∧ W.vertices ≤ 2*x.1.rows

variable {X Y : Snapshot x.1.rows x.1.pairs x.2.1}

theorem Opened.follow (h : Opened x c X) (p : Prefix x.1.matrix c X Y b) : Opened x c Y := by
  obtain ⟨K,W,f,l,g,w⟩ := h.paid
  exact ⟨K,W,_,l,concat g p,w⟩

theorem Opened.bound (h : Opened x c X) (p : Prefix x.1.matrix c X Y b) :
    b.area + coins b ≤ 15000*x.1.rows*logFactor x.1.rows ∧
      b.special ≤ 96*logFactor x.1.rows := by
  obtain ⟨K,W,f,l,g,w,a,u⟩ := h.paid
  obtain ⟨j,k,_⟩ := (concat g p).w6 l w a u
  unfold coins
  simp only [NR53.Counts.append] at j k
  omega

end NR53.Branched.Rescan.Outer
