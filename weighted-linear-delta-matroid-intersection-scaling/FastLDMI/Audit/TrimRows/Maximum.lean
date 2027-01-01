import FastLDMI.Audit.TrimRows.Paid
import FastLDMI.Tier.Maximum.Solve

/-! The initial receipt is the actual extract call. Combined with all pivot receipts it bounds the costs of creating every input table and every pruned table used by the fixed-table search. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]
    [Field K] [DecidableEq K]

open FixedFrames

open Arbor Tier

set_option synthInstance.maxSize 1100

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem extract_filled (tt : Axis T) (ii : Axis (Axes T I)) (u : Arbor.Store (Axes T I) K) :
    Filled (Maximum.extract tt ii u) := by
  let v := DTree.Index.ofAxis ii
  let x := v.add v
  let y := (DTree.Index.ofAxis tt).add x.value
  refine ⟨y.value,DTree.Root.access u,rfl,?_⟩
  let z := y.value.table (DTree.Root.access u)
  change z.cost ≤ x.cost+y.cost+z.cost+18
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

def maximum (g : Kernels) (tt : Axis T) (ii : Axis (Axes T I))
    (s : Finset T) (u : Arbor.Store (Axes T I) K) : Log T (Axes T I) K :=
  let x := Maximum.extract tt ii u
  let y := loop ⟨g,tt,ii⟩ (tt.len+1) x.value s (tt.len+1)
  ⟨⟨y.out.value,x.cost+y.out.cost+15⟩,y.inputs,x::y.receipts⟩

theorem maximum_eq (g : Kernels) (tt : Axis T) (ii : Axis (Axes T I))
    (s : Finset T) (u : Arbor.Store (Axes T I) K) :
    (maximum g tt ii s u).out = Maximum.solve g tt ii s u := by
  simp only [maximum,loop_eq]
  rfl

theorem maximum_paid (g : Kernels) (tt : Axis T) (ii : Axis (Axes T I))
    (s : Finset T) (u : Arbor.Store (Axes T I) K) :
    let p := maximum g tt ii s u
    List.IsPrefix (p.inputs.map Prod.fst) (p.receipts.map Result.value) ∧
    (∀ q ∈ p.receipts, Filled q) ∧ debits tt ii p ≤ (Maximum.solve g tt ii s u).cost := by
  let x := Maximum.extract tt ii u
  let y := loop ⟨g,tt,ii⟩ (tt.len+1) x.value s (tt.len+1)
  obtain ⟨e,a,b⟩ := loop_paid ⟨g,tt,ii⟩ (tt.len+1) x.value s (tt.len+1)
  refine ⟨e,?_,?_⟩
  · intro q h
    rcases List.mem_cons.mp h with rfl|n
    · exact extract_filled tt ii u
    · exact a _ n
  · rw [← maximum_eq]
    change debits tt ii y ≤ y.out.cost at b
    change debits tt ii (maximum g tt ii s u) ≤ x.cost+y.out.cost+15
    have t : debits tt ii (maximum g tt ii s u) = x.cost+debits tt ii y := by
      simp only [debits,maximum,x,y,List.map_cons,List.sum_cons,add_assoc]
    rw [t]
    exact (Nat.add_le_add_left b _).trans (Nat.le_add_right _ _)

end
end FastLDMI.Audit.TrimRows
