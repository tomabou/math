import FastLDMI.Audit.Peak.Stream
import FastLDMI.Audit.Peak.Scatter
import FastLDMI.Blocking.Pipe.Tier.LiteSlice

/-!
# Materializing the local linear combination

There are no assumptions on the pivot, the width, or the initial
contents of the storage. The local result contract is exact even if
the chosen denominator is zero. Only addresses on the slab are used.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

variable (old : I → K)

def blend (k : I) (l : List I) : Evaluation (I → K) :=
  let z := coefficient x y k
  let r := scatter (residual x y z.value) old l
  ⟨r.value,[.load,.load,.load,.jump] ++ z.events ++
    [.load,.load,.load,.load,.jump] ++ r.events ++ [.store,.jump]⟩

theorem blend_ok (o : Arms.Dag.Order I) (H : Finset I) (k : I) :
    Copies old H (blend x y old k (entries o H)) (localBlend H x.row y.row k) := by
  obtain ⟨v,c⟩ := coefficient_ok x y k
  constructor
  · intro i
    simp only [blend,scatter_read,entries_mem,localBlend,(residual_ok x y _ i).1,v,
      later,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  · have a := x.small
    have b := y.small
    have t := scatter_bound (residual x y (coefficient x y k).value) old (entries o H)
      18 (fun i _ => by have := (residual_ok x y (coefficient x y k).value i).2; omega)
    rw [entries_length] at t
    simp only [blend,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 12 + 16 + 1 + 7 + H.card * 23
    omega

def residue (k : I) (l : List I) : Evaluation (I → K) :=
  let t := y.read k
  let b := if t.value = 0 then blend x y old k l else blend y x old k l
  ⟨b.value,t.events ++ [.zero,.branch,.load,.load,.load,.load,.jump] ++
    b.events ++ [.store,.jump]⟩

theorem residue_ok (o : Arms.Dag.Order I) (H : Finset I) (k : I) :
    Copies old H (residue x y old k (entries o H)) (localResidue H x.row y.row k) := by
  have l := (y.cost k).trans y.small
  obtain ⟨u,b⟩ := blend_ok x y old o H k
  obtain ⟨v,c⟩ := blend_ok y x old o H k
  simp only [residue,Input.value,localResidue,Copies,List.length_append,List.length_cons,
    List.length_nil]
  split_ifs
  · refine ⟨u,?_⟩
    change _ ≤ 8 + 1 + 9 + _ + 3
    omega
  · refine ⟨v,?_⟩
    change _ ≤ 8 + 1 + 9 + _ + 3
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
