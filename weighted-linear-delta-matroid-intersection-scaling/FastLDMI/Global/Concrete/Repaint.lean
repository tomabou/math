import FastLDMI.Blocking.Pipe.Tier.LiteTags

/-! # A color table is repainted by a list of scalar writes -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X]


def recolor (v : Tag I) (p : I → I) : List I → Result (I → I)
  | [] => ⟨p,0⟩
  | i::l =>
    let u := recolor v p l
    let x := if i ∈ v.bits then v.low.getD i else p i
    ⟨Function.update u.value i x,
      u.cost+(readNode 2+fetch1+test1+readNode 2+fetch1+store1+pass1)⟩

omit [Fintype I] in
theorem recolor_eq (v : Tag I) (p : I → I) (l : List I) :
    recolor v p l =
      ⟨fun i => if i ∈ l ∧ i ∈ v.bits then v.low.getD i else p i,
        l.length*(readNode 2+fetch1+test1+readNode 2+fetch1+store1+pass1)⟩ := by
  induction l with
  | nil => simp [recolor]
  | cons i l ih =>
    simp only [recolor,ih,List.length_cons,Nat.succ_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem repaint (o : Arms.Dag.Order I) (H : Finset I) (v : Tag I) (p : I → I)
    (h : v.bits ⊆ H) :
    (let u := recolor v p (entries o H)
     Result.mk u.value (fields 2+callWith 3+produce 1+u.cost)) =
    Tag.update H p v := by
  rw [recolor_eq,entries_length]
  simp only [entries_mem,Tag.update]
  congr 1
  funext i
  by_cases m : i ∈ v.bits
  · simp [m,h m]
  · simp [m]

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
