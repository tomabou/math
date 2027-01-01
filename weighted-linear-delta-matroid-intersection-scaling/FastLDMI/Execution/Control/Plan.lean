import FastLDMI.Execution.Control.Configure
import FastLDMI.Execution.Control.Widths
import FastLDMI.Blocking.Pipe.Tier.Choice

/-! The epoch plan tests two sizes. The only quotient used here is division by the positive constant 16 on the selected branch. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Tier.Epoch Tier.Epoch.Schedule Control

def planRun (E : Seed) (x : Curve.Schedule) (d : Curve.Sizes) (G : ℕ) : Calc Plan :=
  let r := x.point.granularity
  let q := powerRun x.base (3*r)
  let u := if d.globalRank < G then d.localRank/16 else 0
  let e : Event × List ℕ := if d.globalRank < G then (.divide,[d.localRank,16,u])
    else (.literal,[0])
  ⟨⟨E,q.value,u⟩,mark (List.replicate 12 .load) ++ [(.arithmetic,[3,r,3*r])] ++
    transfer [x.base,3*r] ++ q.record ++ [(.compare,[d.globalRank,G]),e] ++ deliver 3⟩

theorem plan_agrees (E : Seed) (x : Curve.Schedule) (d : Curve.Sizes) (G : ℕ) :
    (planRun E x d G).Agrees (plan E x d G) := by
  simp only [Calc.Agrees,planRun,plan,quarter,(power_agrees _ _).1,(power_agrees _ _).2,
    List.length_append,List.length_cons,List.length_nil,transfer_cost,deliver_cost,
    mark,List.length_map,List.length_replicate]
  exact ⟨trivial,rfl⟩

theorem plan_within (E : Seed) (x : Curve.Schedule) (d : Curve.Sizes) (a : Curve.Balanced d)
    (s : d.capacity ≤ b) (g : G ≤ b) (z : 16 ≤ b) (p : 0 < x.base)
    (m : 12*x.point.granularity ≤ b) (w : x.base^(12*x.point.granularity) ≤ b) :
    Within b (planRun E x d G).record := by
  have h := (a.rank.trans a.high).trans s
  have i := (Nat.div_le_self d.localRank 16).trans h
  have j := a.high.trans s
  have r := x.point.positive
  have t := (Nat.le_self_pow (by omega : 12*x.point.granularity ≠ 0) _).trans w
  simp only [planRun,within_join]
  refine ⟨⟨⟨⟨⟨bare _ _,?_⟩,transfer_bound ?_⟩,power_within p le_rfl (by omega) m w⟩,?_⟩,
    deliver_bound _ _⟩
  · simp [Within];omega
  · simp;omega
  · split <;> simp [Within] <;> omega

end FastLDMI.Steps.Arithmetic
