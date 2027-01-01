import FastLDMI.Global.Concrete.Columns
import FastLDMI.Pulse.Core

/-! # Exact initialization time for the queue pass -/

open Finset LDMI Sum
namespace FastLDMI.Arms.TJ.Queue.Installed
open Dag Lane
noncomputable section
variable {A I V K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I]
    [Field K] [DecidableEq K]

/-- Relabel each pair by the physical-column tag. -/
def relabel (A : Type) : List (I × I) → Measured (List (Idx A I × Idx A I))
  | [] => ⟨[],2⟩
  | j::js =>
    let t := relabel A js
    ⟨(pos j.1,pos j.2)::t.result,
      t.time+steps [.read,.read,.jump,.read,.read,.jump,.write,.write,.read,.read,
        .jump,.write,.write]⟩

omit [Fintype I] [LinearOrder I] in
theorem relabel_ok (A : Type) (T : List (I × I)) :
    relabel A T = ⟨tags A T,2+T.length*13⟩ := by
  induction T with
  | nil => rfl
  | cons j js ih =>
    rw [relabel,ih]
    simp only [tags,List.map_cons,List.length_cons,steps,List.length_nil,Nat.add_mul,one_mul]
    congr 1

structure Bundle (V A I K : Type) where
  source : A → V
  tags : List (Idx A I × Idx A I)
  data : Idx A I → Option (Cell A I K)

/-- Physical startup of `Generate`. Source labels have consecutive
addresses. The last bit of every column is the answer of the activity
scan. All column positions, including source positions, are written.
Seven spare ticks per physical position are part of the uniform slot
initialization charge, independently of the data. -/
def setUp (l : List V) (J : V → Board I K) (H : I → I → K)
    (o : Order (Idx (Start l) I)) (p : Start l) (S : Finset I) (T : List (I × I)) :
    Measured (Bundle V (Start l) I K) :=
  let v := Pulse.vector l
  let π := fun a => v.val (OrderDual.ofDual a)
  let C := feed π J H
  let t := table p S C o.axis o.axis.indices
  let y := relabel (Start l) T
  ⟨⟨π,y.result,t.result⟩,v.time+t.time+y.time+
    steps [.read,.read,.write,.write,.read,.read,.jump,.write,.write,.write] +
    Fintype.card I*steps [.read,.read,.jump,.write,.write,.read,.write]⟩

theorem setUp_exact [Fintype V] [DecidableEq V] (l : List V) (J : V → Board I K) (H : I → I → K)
    (o : Order (Idx (Start l) I)) (p : Start l) (S : Finset I) (T : List (I × I)) :
    let u := setUp l J H o p S T
    let π := designation l
    let C := feed π J H
    let r := flash o π J H
    u.result.source = π ∧ u.result.tags = tags (Start l) T ∧
      (∀ i, u.result.data i = some ⟨unify p i,decide (i ∈ push (Start l) S),symbols C i,
        decide (i ∈ r.result)⟩) ∧ u.time = startup o T + r.time := by
  simp only [setUp,Pulse.vector_val,relabel_ok]
  refine ⟨rfl,trivial,?_,?_⟩
  · rw [flash_eq]
    exact fun i => installed (designation l) J H o.axis p S i
  rw [table_time,Pulse.vector_time]
  have b : o.axis.indices.length = l.length + Fintype.card I := by
    change o.axis.len = _
    rw [Axis.length_eq]
    simp [Idx,Start]
  simp only [startup,flash,steps,List.length_cons,List.length_nil,Axis.len,b]
  ring

end
end FastLDMI.Arms.TJ.Queue.Installed
