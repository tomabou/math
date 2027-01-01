import FastLDMI.Blocking.Pipe.Tier.LiteAscend

/-! # Single-page mask construction using one pass of individual probes -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X]


/-- Every visit writes the bit returned by a scalar expression. The new
array is owned exclusively and only its listed positions are exposed. -/
def bits (f : I → Result Bool) : List I → Result (Finset I)
  | [] => ⟨∅,0⟩
  | i::l =>
    let u := bits f l
    let v := f i
    ⟨if v.value then insert i u.value else u.value,
      u.cost+(readNode 2+v.cost+store1+pass1)⟩

omit [Fintype I] in
theorem bits_eq (p : I → Prop) [DecidablePred p] (n : ℕ) (l : List I) :
    bits (fun i => ⟨decide (p i),n⟩) l =
      ⟨l.toFinset.filter p,l.length*(readNode 2+n+store1+pass1)⟩ := by
  induction l with
  | nil => simp [bits]
  | cons i l ih =>
    by_cases h : p i <;>
      simp [bits,ih,h,filter_insert,Nat.succ_mul,Nat.add_assoc]

theorem pass (o : Arms.Dag.Order I) (H : Finset I) (p : I → Prop) [DecidablePred p]
    (n : ℕ) :
    bits (fun i => ⟨decide (p i),n⟩) (entries o H) =
      ⟨H.filter p,H.card*(readNode 2+n+store1+pass1)⟩ := by
  rw [bits_eq,entries_set,entries_length]

theorem both (o : Arms.Dag.Order I) (H U V : Finset I) (k : I) :
    (let b := bits (fun i => ⟨decide (i = k ∨ i ∈ U ∨ i ∈ V),2*fetch1+3*test1⟩)
        (entries o H)
     Result.mk b.value (localOps 4 0 2+callWith 4+b.cost)) =
    Parcel.together H U V k := by
  rw [pass]
  simp only [Parcel.together,Nat.add_assoc]
  congr 1
  ext
  simp

theorem group (o : Arms.Dag.Order I) (H : Finset I) (p : I → I) (k : I) :
    (let x := p k
     let b := bits (fun i => ⟨decide (p i = x),fetch1+test1⟩) (entries o H)
     Result.mk (Tag.mk b.value (some x))
       (fetch1+produce 2+produce 2+callWith 2+b.cost)) =
    Tag.group H p k := by
  simp only
  rw [pass]
  simp only [Tag.group,fiber,Nat.add_assoc]

theorem union (o : Arms.Dag.Order I) (H : Finset I) (x y : Tag I)
    (hx : x.bits ⊆ H) (hy : y.bits ⊆ H) :
    (let b := bits (fun i => ⟨decide (i ∈ x.bits ∨ i ∈ y.bits),2*fetch1+test1⟩)
       (entries o H)
     Result.mk (Tag.mk b.value (earlier x.low y.low))
       (fields 4+2*test1+test1+produce 2+produce 2+callWith 2+b.cost)) =
    Tag.union H x y := by
  rw [pass]
  simp only [Tag.union,Nat.add_assoc]
  congr 2
  ext i
  simp only [mem_filter,mem_union]
  exact and_iff_right_of_imp (Or.rec (fun h => hx h) (fun h => hy h))

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
