import FastLDMI.Blocking.Pipe.Tier.LiteBuckets

/-! # Two-pass initialization and scattering of key lists -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X]


def clear (a : X → List X) : List X → Result (X → List X)
  | [] => ⟨a,0⟩
  | i::l =>
    let t := clear a l
    ⟨Function.update t.value i [],t.cost+store1⟩

omit [Fintype X] in
theorem clear_eq (a : X → List X) (l : List X) :
    clear a l = ⟨fun i => if i ∈ l then [] else a i,l.length*store1⟩ := by
  induction l with
  | nil => simp [clear]
  | cons i l ih =>
    simp only [clear,ih,List.length_cons,Nat.succ_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

def send (σ : X → X) (Z : Finset X) : (X → List X) → List X → Result (X → List X)
  | a, [] => ⟨a,0⟩
  | a, i::l =>
    let b := push σ Z a i
    let t := send σ Z b l
    ⟨t.value,t.cost+(test1+3*fetch1+test1+readNode 2+produce 2+store1+pass1)⟩

omit [Fintype X] in
theorem send_eq (σ : X → X) (Z : Finset X) (a : X → List X) (l : List X) :
    send σ Z a l =
      ⟨l.foldl (push σ Z) a,
        l.length*(test1+3*fetch1+test1+readNode 2+produce 2+store1+pass1)⟩ := by
  induction l generalizing a with
  | nil => simp [send]
  | cons i l ih => simp only [send,ih,List.foldl_cons,List.length_cons,Nat.succ_mul]

theorem scatter (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (a : X → List X) :
    (let c := clear a d.axis.indices
     let t := send σ Z c.value d.axis.indices
     Result.mk t.value (2*callWith 4+produce 1+c.cost+t.cost)) =
    build d σ Z := by
  have he (i : X) : i ∈ d.axis.indices :=
    List.mem_toFinset.mp (by simp [Axis.complete])
  simp only [clear_eq,he,if_true,send_eq,build,Axis.len,Nat.add_assoc,Nat.mul_add]

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
