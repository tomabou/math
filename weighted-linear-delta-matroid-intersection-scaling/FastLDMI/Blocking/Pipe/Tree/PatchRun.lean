import FastLDMI.Blocking.Pipe.Tree.PatchApply

/-! A work-matrix update consumes the compact indices of one selected site and the packet returned by the actual pivot. -/

namespace FastLDMI.Blocking.Tree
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

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

def run (θ : MM.Kernels) (B : Sq K N) (p : Physical.Packet K N) (S : Finset (Fin N)) :=
  let g := flags S
  let t := compact g.value
  let z := applyAt θ t.value.index B p.update.terms
  Result.mk z.value (callWith 1+g.cost+callWith 1+t.cost+fields 5+callWith 4+z.cost+produce 1)

theorem exact (a : Permit θ N q C) (e : S.Nonempty)
    (B : Sq K N) (p : Physical.Packet K N) (u v : Fin N) :
    (run θ B p S).value u v =
      if u ∈ S ∧ v ∈ S then B u v + delta p.update.terms u v else B u v := by
  have h := MM.Schur.compact_chosen (flags S).value
  have w := apply_spec a (by rw [h.card,flags_value];exact card_pos.mpr e) h B
    p.update.terms u v
  rw [flags_value] at w
  exact w

theorem time (a : Permit θ N q C) (e : S.Nonempty)
    (B : Sq K N) (p : Physical.Packet K N) :
    (run θ B p S).cost ≤ 1000*C*(S.card*S.card) +
      1400*C*(S.card*q*p.update.terms.length) + 100*N := by
  have h := MM.Schur.compact_chosen (flags S).value
  have l := apply_time a (by rw [h.card,flags_value];exact card_pos.mpr e) h B p.update.terms
  have c := Physical.compact_local (flags S).value
  conv at l => rhs;rw [h.card,flags_value]
  rw [h.card,flags_value] at c
  have u := Nat.le_mul_of_pos_left (S.card*S.card) a.charge
  have v := Nat.le_mul_of_pos_left S.card (card_pos.mpr e)
  have y := card_pos.mpr e
  have r := a.positive
  simp only [run,flags_time,callWith,sendArgs,fields,produce,fetch1,pass1,returnArgs,store1]
  ring_nf at u v l c ⊢
  omega

end Patch

end
end FastLDMI.Blocking.Tree
