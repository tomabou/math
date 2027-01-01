import FastLDMI.Blocking.Pipe.Scalar.FactorValidity

/-! The setup for a pivot of size k consumes O(N q k) plus the verified elimination and panel tariffs. No whole-table read is hidden in preparing a pivot. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

theorem fetch_time (qv : 0 < q) (p : x.table.pending.length ≤ q)
    (e : 0 < k) (y : k ≤ N) :
    price N k x.table.pending.length ≤ 500*(N*k*q) := by
  have v := probe_time p qv
  have d := Nat.mul_le_mul_left (N*k) v
  have a := Nat.mul_le_mul_right k y
  have b := Nat.mul_le_mul_right (accessCost x.table.pending.length) a
  have z := Nat.le_mul_of_pos_right N e
  have w := Nat.le_mul_of_pos_right (N*k) qv
  unfold price
  simp only [callWith,produce,fields,sendArgs,returnArgs,pass1,store1,fetch1,MM.loopCost]
  ring_nf at d a b z w ⊢
  omega

theorem action_time (v : Permit θ N q C) (p : x.table.pending.length ≤ q)
    (e : 0 < k) (y : k ≤ N) (f : Fin k → Fin N) :
    (action θ.wide x f).cost ≤ 1200*C*(N*k*q) := by
  have z := fetch_time v.root_pos p e y
  have a := v.invert K e y (x.coreAt f)
  have b := thin_fee (K:=K) v e y le_rfl
  have w := factors_time (x.leftAt f*(eliminate θ.wide (x.coreAt f)).value.1) (x.rightAt f)
  have i := Nat.mul_le_mul_left C (Nat.mul_le_mul_right q (Nat.mul_le_mul_right k y))
  have h := Nat.le_mul_of_pos_left (N*k*q) v.charge
  have j := Nat.le_mul_of_pos_right (N*k) v.root_pos
  have t := Nat.le_mul_of_pos_right N e
  simp only [action,fetchParts_eq,thin_eq v.square e,callWith,produce,fields,sendArgs,
    returnArgs,pass1,store1,fetch1]
  ring_nf at z a b w i h j t ⊢
  omega

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
