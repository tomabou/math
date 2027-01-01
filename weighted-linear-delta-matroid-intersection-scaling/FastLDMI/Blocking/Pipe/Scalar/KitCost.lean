import FastLDMI.Blocking.Pipe.Scalar.Kit

/-! Bound all table initialization before the first stage is run. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

variable {mode : Bool} {batch limit : ℕ} {bids : List (Bid D I K)}
namespace Setup
local notation "Nrows" => Fintype.card I

theorem memory : memoryWidth n cap = n + Bank.size n cap + 1 := by
  rw [memoryWidth,Bank.size_eq]
  omega

theorem compile_cost (h : DenseRow o) :
    (compile o h A S L φ width depth cap mode).cost ≤
      (depth+1)*(800*memoryWidth Nrows cap) := by
  have a := labels_cost Nrows cap
  have b := rows_cost o h cap
  have c := slotNames_cost Nrows cap
  have d := invoke_time (clearCode K o.axis) ()
  have e := invoke_time (blankRow K o.axis) ()
  have f := invoke_time (identityTable K (Bank.order Nrows cap).axis) ()
  have g := invoke_time (omitCode K o.axis) (L,S)
  have j := prepareBands_cost (K:=K) o (invoke (omitCode K o.axis) (L,S)).value width depth
  have z := seedLine_cost (zone o A S L φ cap mode) (slotNames Nrows cap).value L
    (prepareBands K o (invoke (omitCode K o.axis) (L,S)).value width depth).value
  rw [prepareBands_value h,Bank.rows_length,zone_size] at z
  have l := Nat.mul_le_mul_left depth (show 90*(o.axis.len+1) +
      480*memoryWidth Nrows cap ≤ 800*memoryWidth Nrows cap by
        rw [Axis.length_eq,memory];omega)
  rw [Nat.mul_add] at l
  have z' := show
      (seedLine (zone o A S L φ cap mode) (slotNames Nrows cap).value L
        (prepareBands K o (invoke (omitCode K o.axis) (L,S)).value width depth).value).cost ≤
      depth*(480*memoryWidth Nrows cap)+4 from by
        rw [prepareBands_value h];exact z
  simp only [compile,emptySet]
  rw [Nat.add_mul,one_mul,memory]
  simp only [memory,Axis.length_eq,Fintype.card_fin] at a b d e f g j z' l
  have op : bootOps ≤ 200 := by decide
  omega

end Setup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
