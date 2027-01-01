import FastLDMI.Execution.Steps.Operations

/-! The two conditional subprograms in the update are the optional
parent read and the decision whether to keep the old contact. -/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Spoke Scan.Machine
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
  {s : State V K} {i j : V} {a : Ledger V}

set_option maxHeartbeats 350000 in
theorem duration (d : Axis V) (D : Data V K) (hp : a.2 (s.tag i) = s.first (s.tag i))
    (hz : a.1 j = s.seen j) :
    Same (Spoke.fresh d K) (((D,readAt s a),i),j) (((D,s),i),j) := by
  let p := ((Code.left d K (Data V K) (State V K)).first V).first V
  let q := ((Code.right d K (Data V K) (State V K)).first V).first V
  let v := (Code.right d K (Code.Context V K) V).first V
  let t := Code.right d K (Ask V K) V
  let U := (((D,readAt s a),i),j)
  let W := (((D,s),i),j)
  have P : Same p U W := Same.first (Same.first (Same.atom _))
  have Q : Same q U W := Same.first (Same.first (Same.atom _))
  have F : Same (p.trialCell q v t) U W := Same.trial P Q (Same.first (Same.atom _)) (Same.atom _) hp
  have M : Same (q.seen t) U W := Same.binary (Same.use Q) (Same.atom _)
  unfold Spoke.fresh
  refine Same.cast (Same.cap (Same.pair (Same.binary M (Same.use (Same.use F)))
    (Same.branch (Same.binary M (Same.use (Same.use (Same.use F)))) ?_ ?_ ?_)))
  · exact Same.binary (Same.use Q) (Same.atom _)
  · exact Same.use (Same.first (Same.atom _))
  · dsimp only
    rw [columns hp]
    change (a.1 j || _) = _
    rw [hz]

end FastLDMI.Steps.ActiveRow
