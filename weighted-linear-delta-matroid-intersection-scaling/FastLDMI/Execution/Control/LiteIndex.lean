import FastLDMI.Execution.Control.Refine
import FastLDMI.Blocking.Pipe.Tier.LiteAddresses

/-! One optional division on a row rank returns precisely the band number and within-page offset used by the sparse reader. -/

namespace FastLDMI.Steps.Arithmetic
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
variable {I X K D : Type} [LinearOrder I] [Fintype I] [LinearOrder X] [Fintype X]
  [Field K] [DecidableEq K] {s : Domain I} {n t : ℕ}

namespace Index
open Blocking.Route.Pipe.Memo.Bank (rank)

theorem page (v : s.Valid) (i : I) :
    Refines (rank i).val s.width (bandOf s.width i) (address i s.width)
      (s.width*s.levels) ∧
    bandOf s.width i < s.levels ∧ address i s.width < s.width ∧
    address i s.width + s.width * bandOf s.width i = (rank i).val := by
  have e := Domain.inside v i
  have a : 0 < s.levels := (Nat.zero_le _).trans_lt e
  exact ⟨refines ((rank i).isLt.le.trans v.enough) (Nat.le_mul_of_pos_right _ a),
    e,entry_bound v.positive i,Nat.mod_add_div ..⟩

end Index

end FastLDMI.Steps.Arithmetic
