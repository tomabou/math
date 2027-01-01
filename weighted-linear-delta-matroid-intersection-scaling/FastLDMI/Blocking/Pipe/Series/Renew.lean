import FastLDMI.Blocking.Pipe.Series.Retain

/-! Materialize the renewed palette, resetting any newly admitted label to its own color. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

def paletteUpdate (U T : Finset (Fin N)) (φ : Fin N → Fin N) :=
  let p := Activation.lane N true
  let a := Recolor.earliest U T φ p.value
  let y := tabulate (Bound.given N) fun i =>
    Result.mk (if i ∈ U then (a.value (φ i)).getD i else i)
      (3*fetch1+test1+readNode 1+pass1+produce 1)
  Result.mk y.value (callWith 2+p.cost+callWith 4+a.cost+callWith 2+y.cost+produce 1)

theorem palette_value (U T : Finset (Fin N)) (φ : Fin N → Fin N) :
    (paletteUpdate U T φ).value = renew U T φ := by
  simp only [paletteUpdate,MM.tabulate_uniform,Activation.lane,if_true]
  funext i
  unfold renew
  by_cases e : i ∈ U
  · rw [if_pos e,if_pos e]
    unfold Route.Pipe.restrict pin
    split
    · rename_i h
      have d := Recolor.earliest_seen U T φ (List.finRange N) i _ (List.pairwise_lt_finRange N)
        (List.mem_finRange _) (min'_mem _ h) (fun j m => min'_le _ _ m)
      rw [d];rfl
    rename_i h
    rw [Recolor.earliest_empty _ _ _ _ _ fun j _ m => h ⟨j,m⟩]
    rfl
  simp [e]

theorem palette_time (U T : Finset (Fin N)) (φ : Fin N → Fin N) :
    (paletteUpdate U T φ).cost ≤ 60*N+50 := by
  have a := Recolor.earliest_time U T φ (Activation.lane N true).value
  rw [Activation.lane_length] at a
  simp only [paletteUpdate,Activation.lane_time,MM.tabulate_uniform,MM.loopCost]
  scalar_charges

end
end FastLDMI.Blocking.Tree
