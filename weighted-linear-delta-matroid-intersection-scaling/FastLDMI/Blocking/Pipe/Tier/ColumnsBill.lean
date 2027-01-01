import FastLDMI.Blocking.Pipe.Tier.Columns

/-! A width k request pays the base Nq price and N·a per additional column. -/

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

theorem window_price (N : ℕ) : (window N).cost ≤ 50*(N+1) := by
  simp only [window,MM.tabulate_uniform,MM.loopCost]
  scalar_charges

theorem tall (v : Quick θ E b N q a C) (h : u.pending.length ≤ q)
    (f : Fin k → Fin N) :
    (columns E b a u f).cost ≤ 230000*C*(N*(q+a*k)) := by
  have t := fetch_spec v.table.ticket v.full.positive v.half.root_pos u (window N).value
    (List.ofFn f) le_rfl h
  let z := Numeric.fetch E b a u (window N).value (List.ofFn f)
  have l : z.cost ≤ 225500*C*(N*(q+a*k)) := by
    apply (Nat.mul_le_mul_right_iff v.half.root_pos).mp
    have y := t.2
    rw [List.length_ofFn] at y
    refine y.trans (le_of_eq ?_)
    rw [←v.half.root];ring
  have d := flatten_time (k:=k) z.value
  have e : z.value.length = k := by
    dsimp only [z];rw [t.1,List.length_map,List.length_ofFn]
  rw [e] at d
  have p := v.full.positive
  have g := v.half.root_pos
  have u₁ := Nat.le_mul_of_pos_left k p
  have u₂ := (Nat.le_mul_of_pos_right N v.full.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.full.charge)
  have u₃ := (Nat.le_mul_of_pos_right (N*k) g).trans (Nat.le_mul_of_pos_left _ v.full.charge)
  have w := window_price N
  have a := labels_cost f
  dsimp only [z] at l d
  simp only [columns,labels_value,callWith,fields,sendArgs,fetch1,store1,pass1,produce,returnArgs]
  ring_nf at d l u₂ u₃ ⊢
  omega


end Tall

end
end FastLDMI.Blocking.Tree.Tier
