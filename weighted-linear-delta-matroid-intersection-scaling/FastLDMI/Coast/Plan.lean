import FastLDMI.Coast.Data

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar


/-- The information needed to compile the terminal schedule. -/
structure Plan (h q : V → V) (B : Matrix V V K) (A : Site V K)
    (p : V) (H : Finset V) (l r : List V) (P : List (Site V K)) (s : Finset V) : Prop where
  fielding : Fielding h q B H p l r
  calm : Calm h B A.zone
  active : Bright h B A
  route : Route h q B A P (H ∪ s)
  tail : Tail h q B p H s

namespace Plan
variable (z : Plan h q B A p H l r P s)
include z
theorem sub : H ∪ s ⊆ A.zone := z.route.lane.sub

theorem length : (P.map (fun X => X.zone.card)).sum + s.card ≤ r.length := by
  have a := (total z.route.lane.journey).1
  rw [card_union_of_disjoint z.tail.sep] at a
  have e : r.length = Hᶜ.card := by
    rw [←List.toFinset_card_of_nodup z.fielding.row.short]
    congr 1
    ext; simp [z.fielding.row.minor]
  have := card_le_univ A.zone
  have := card_add_card_compl H
  omega
end Plan

/-- Build the unit source at the hub by scalar comparisons. -/
def pivot (v : Axis V) (p : V) (K : Type) [Field K] :=
  Pulse.tab v fun j => do
    let t ← Pulse.equal v p j
    Pulse.test t (fun _ => Pulse.ref (1:K)) (fun _ => Pulse.ref 0)

omit [Fintype V] in
theorem pivot_eq (v : Axis V) (p : V) (K : Type) [Field K] :
    (pivot v p K).val = Star.unitVec K p ∧ (pivot v p K).time ≤ 4 + v.len*11 := by
  constructor
  · ext; simp [pivot,Pulse.tab_val,Pulse.test_val,Pulse.equal,Star.delta]
  apply Pulse.tab_le v (n := 7)
  intro j; simp only [Pulse.bind_time,Pulse.equal,Pulse.test_time,Pulse.ref_time,ite_self]
  decide


end
end FastLDMI.Coast
