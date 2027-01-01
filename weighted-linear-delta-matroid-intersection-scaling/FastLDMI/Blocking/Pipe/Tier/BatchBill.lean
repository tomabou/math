import FastLDMI.Blocking.Pipe.Tier.BatchProof

/-! A successful update costs O(Nq + N·a·k), including compaction and appending the k factors. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}


namespace Tall
variable {u : Square N K} {E : MM.Seed} {f : Fin k → Fin N} {c₀ : ℕ}
  {x : Physical N K} {s : Latch (Fin N)} {p : ℕ} {m₀ : Flags N}

theorem count (v : Quick θ E b N q a C) (p : x.table.pending.length ≤ q)
    (o : 0 < k) (f : Fin k → Fin N) :
    (make θ E b a x f).value.terms.length = k := by
  simp only [make_same v p,Physical.action_value v.full.square o,Physical.build,bundle_len]

theorem batch_cost (v : Quick θ E b N q a C) (p : x.table.pending.length ≤ q)
    (e : U.Nonempty) (l : U.card ≤ q) :
    (batch θ E b a x U).cost ≤ 480000*C*(N*(q+a*U.card)) := by
  let F := (flags U).value
  let h := (compact F).value
  have y : h.size = U.card := by
    rw [show h.size = (MM.Schur.mask F).card from (MM.Schur.compact_chosen _).card]
    exact congrArg _ (flags_value _)
  have t := Physical.compact_local F
  have o : 0 < h.size := y.symm ▸ card_pos.mpr e
  have z := make_time v p o (y.le.trans l) h.index
  have n := concat_cost (make θ E b a x h.index).value.terms x.table.pending
  rw [count v p o] at n
  have d := y.le.trans (l.trans (q_le v))
  have g := Nat.mul_le_mul_right h.size d
  have r := v.full.positive
  have u := (Nat.le_mul_of_pos_right N v.full.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.full.charge)
  have t₀ := (Nat.le_mul_of_pos_right (N*h.size) v.half.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.full.charge)
  rw [←y]
  simp only [batch,flags_time,callWith,fields,sendArgs,fetch1,pass1,store1,produce,returnArgs]
  dsimp only [h,F] at *
  ring_nf at z n g t u t₀ ⊢
  omega


end Tall

end
end FastLDMI.Blocking.Tree.Tier
