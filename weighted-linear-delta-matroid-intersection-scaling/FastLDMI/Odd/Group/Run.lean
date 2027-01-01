import FastLDMI.Odd.Group.Lookup

/-!
# Running all slots of a sorted laminar table

The per-slot chain charges are summed individually, with no
padding to the largest support.
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}
variable {u M N α : ℕ} {gk : Kernels} {ε B C T H : ℝ}
variable [DecidableEq K]
open Scaling

def grouped (s : Seed) (bank : Bank) (P : Problem K d p) : Result (Rect K p d) :=
  let l := allLeaders P.sets
  let b := tabulate (Bound.given p) (one s bank P l.value)
  let y := lookup l.value b.value
  ⟨y.value,1+l.cost+1+b.cost+1+y.cost⟩

def work (α N u M d p r : ℕ) :=
  (512+α)*N*(u*(2*p)+M*(r*(bits d+1)))

theorem sum_bound (S : Fin p → Flags d) (l : Fin p → Fin p) (w : Fin p → ℕ)
    (a : ∀ i, w i ≤ (512+α)*N*(u*((rows l i).size+1)+M*(axes S l i).size))
    (b : ∑ j, (axes S l j).size ≤ r*(bits d+1)) :
    ∑ i, w i ≤ work α N u M d p r := by
  apply (sum_le_sum (fun i _ => a i)).trans
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      sum_add_distrib,total_rows]
  have h : (∑ _i : Fin p, (1:ℕ)) = p := by simp
  rw [h,← two_mul]
  unfold work
  gcongr

theorem Rule.run (h : Rule s bank K N u M α) (t : Sorted P)
    (a : p ≤ N) (f : d+2 ≤ N) (U : Finset (Fin d)) (s₀ : ∀ i, mask (P.sets i) ⊆ U) :
    P.Gives (grouped s bank P).value ∧
    (grouped s bank P).cost ≤ 512*N*(p+1)+work α N u M d p U.card := by
  let l := leader P.sets
  let x := one s bank P l
  have q : Ready P l (fun i => (x i).value) := fun i => (h.block t a f i).1
  obtain ⟨v,b⟩ := q.correct
  have e := sum_bound P.sets l (fun i => (x i).cost+3) (α:=α) (u:=u) (M:=M) (N:=N)
    (fun i => (h.block t a f i).2) (t.ordered.total U s₀)
  have k : 1+leaderCost d p+1+3+1+lookupPrice d p ≤ 512*N*(p+1) := by
    unfold leaderCost lookupPrice infoCost computeCost readPrice loopCost
    nlinarith
  simp only [grouped,leaders_eq,TimeSplit.tabulate_actual]
  refine ⟨v,?_⟩
  change 1+leaderCost d p+1+TimeSplit.totalCost (fun i => (x i).cost)+
    1+(lookup l (fun i => (x i).value)).cost ≤ _
  change (∑ i, ((x i).cost+3)) ≤ _ at e
  simp only [TimeSplit.totalCost]
  omega

end
end FastLDMI.Odd.Group
