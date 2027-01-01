import FastLDMI.Scan.Code.Step
import FastLDMI.Scan.Exact

/-!
# Reading the label table and testing a row
-/

open LDMI
namespace FastLDMI.Scan.Machine.Code
open scoped Classical
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

def labels (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K (1000*(d.len+1)) (fun x : Context V K => x.2.label x.1) := by
  let p := (left d K (Data V K) (State V K)).first V
  let q := (right d K (Data V K) (State V K)).first V
  let k := right d K (Context V K) V
  let t := tab (branch ((q.mode k).use (.isKind .full)) (ratio p q k) (.atom .zero))
  refine cap (asFunction t ?_) ?_
  · intro x
    funext j
    simp [State.label,State.ratio,State.mode,State.parent]
  · norm_num [Atom.time]; omega

def partition (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K (42000*(d.len+1)^2)
      (fun D : Data V K => (output d D,(output d D).label D)) := by
  let p := scan d K
  let t := p.bind ((right d K (Data V K) (State V K)).pair (labels d K))
  refine cap t ?_
  nlinarith [Nat.zero_le (d.len^2)]

def check (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K (256*(d.len+1))
      (fun x : State V K × (V → K) => decide (x.1.detects x.2)) := by
  let p := (left d K (State V K) (V → K)).first V
  let q := (right d K (State V K) (V → K)).first V
  let k := right d K (State V K × (V → K)) V
  let t := (q.atIdx k).sub ((p.coeff k).mul (q.atIdx (p.side k)))
  let f := choose
    (P := fun (x : State V K × (V → K)) i => 0 < x.1.stamp i ∧ x.1.readout x.2 i ≠ 0)
    ((p.stamp k).pos.conj t.nz) (by intro; simp [State.readout])
  let r := option f (.atom (.slot false)) (.atom (.slot true))
  refine cap (asFunction r ?_) ?_
  · intro x
    let P := fun i => 0 < x.1.stamp i ∧ x.1.readout x.2 i ≠ 0
    have s := State.chosen d P
    change (match State.choose d P with | none => false | some _ => true) = _
    cases e : State.choose d P with
    | none =>
      rw [e] at s
      exact (decide_eq_false fun ⟨i,z⟩ => s i z).symm
    | some j =>
      rw [e] at s
      exact (decide_eq_true (show x.1.detects x.2 from ⟨j,s⟩)).symm
  · norm_num [Atom.time]; omega

end
end FastLDMI.Scan.Machine.Code
