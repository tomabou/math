import FastLDMI.Blocking.Pipe.Tier.WideFlipped

/-! Charge the packet including axis selection, factor construction, and the list of retained strokes. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

open Physical
open MM.Schur (eliminate)
namespace Shuttle
variable {x : Physical N K} {U : Finset (Fin N)} {A : Sq K N}

theorem count (v : MM.Schur.Good θ.wide) (o : 0 < k) (x : Physical N K) (f : Fin k → Fin N) :
    (make θ x f).value.terms.length = k := by
  simp only [make_same v o,Physical.action_value v o,Physical.build,bundle_len]

theorem cost (q : Sharp θ N a C) (x : Physical N K) (p : x.table.pending.length ≤ N)
    (e : U.Nonempty) :
    (batch θ x U).cost ≤ 3000*C*(N*a*max x.table.pending.length U.card) := by
  let F := (flags U).value
  let h := (compact F).value
  have y : h.size = U.card := by
    rw [show h.size = (MM.Schur.mask F).card from (MM.Schur.compact_chosen _).card]
    exact congrArg _ (flags_value _)
  have t := Physical.compact_local F
  have o : 0 < h.size := y.symm ▸ card_pos.mpr e
  have l : h.size ≤ N := y.le.trans (by simpa using card_le_univ U)
  have z := make_cost q x o l p h.index
  have n := concat_cost (make θ x h.index).value.terms x.table.pending
  have v : Sweep.Price θ K h.size a C := q o l
  rw [count v.good o] at n
  have g := Nat.mul_le_mul_right h.size l
  have u := Nat.le_mul_of_pos_right N o
  have t₀ := (Nat.le_mul_of_pos_right (N*h.size) v.rate).trans
    (Nat.le_mul_of_pos_left _ v.fixed)
  have a₀ := Nat.mul_le_mul_left (C*N*a) (le_max_right x.table.pending.length h.size)
  rw [←y]
  simp only [batch,flags_time,callWith,fields,sendArgs,fetch1,pass1,store1,produce,returnArgs]
  dsimp only [h,F] at *
  ring_nf at z n g t u t₀ a₀ ⊢
  omega

end Shuttle
end Wide

end
end FastLDMI.Blocking.Tree.Tier
