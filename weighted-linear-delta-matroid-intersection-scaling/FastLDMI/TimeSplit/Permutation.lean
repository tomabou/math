import FastLDMI.TimeSplit.Order

/-!
# Materializing the two directions of the query permutation

Both arrays are stored before the product starts. The inverse uses a
counted scan for each original request, comparing a single index at
each iteration. No tie-breaking convention on equal keys is needed.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}

def rank (o : Fin p → Fin p) (i : Fin p) :=
  total (fun j : Fin p => if o j = i then j.val else 0)

theorem rank_hit {o : Fin p → Fin p} (b : Function.Injective o) (j : Fin p) :
    rank o (o j) = j.val := by
  rw [rank,total_eq,Finset.sum_eq_single j]
  · simp
  · intro a _ h
    rw [if_neg (fun t => h (b t))]
  · simp

theorem rank_lt {o : Fin p → Fin p} (b : Function.Bijective o) (i : Fin p) :
    rank o i < p := by
  obtain ⟨j,rfl⟩ := b.2 i
  rw [rank_hit b.1]
  exact j.isLt

def invert (o : Fin p → Fin p) (b : Function.Bijective o) : Fin p → Fin p :=
  fun i => ⟨rank o i,rank_lt b i⟩

theorem inverse_hit {o : Fin p → Fin p} (b : Function.Bijective o) (i : Fin p) :
    o (invert o b i) = i := by
  obtain ⟨j,rfl⟩ := b.2 i
  have e : invert o b (o j) = j := Fin.ext (rank_hit b.1 j)
  rw [e]

def rankRun (o : Fin p → Fin p) (i : Fin p) :=
  addUp (Bound.given p) fun j =>
    ⟨if o j = i then j.val else 0,1+1+1+1+1+1⟩

theorem rank_run (o : Fin p → Fin p) (i : Fin p) :
    rankRun o i = ⟨rank o i,loopCost p 6⟩ := by
  simp only [rankRun,addUp_uniform]
  rfl

def invertRun (o : Fin p → Fin p) (b : Function.Bijective o) : Result (Fin p → Fin p) :=
  tabulate (Bound.given p) fun i =>
    let z := rankRun o i
    ⟨⟨z.value,by unfold z; rw [rank_run]; exact rank_lt b i⟩,z.cost⟩

theorem invert_run (o : Fin p → Fin p) (b : Function.Bijective o) :
    invertRun o b = ⟨invert o b,loopCost p (loopCost p 6)⟩ := by
  simp only [invertRun,rank_run,tabulate_uniform]
  rfl

def sortRun (a : Fin p → Fin n) : Result (Fin p → Fin p) :=
  let r := sorting a (List.finRange p)
  let z := tabulate (Bound.given p) fun i =>
    fetch r.value (Fin.cast (length a).symm i)
  ⟨z.value,1+1+r.cost+1+z.cost⟩

theorem sort_spec (a : Fin p → Fin n) :
    (sortRun a).value = order a ∧ (sortRun a).cost ≤ 30*(p+1)^2 := by
  let f (i : Fin p) := fetch (indices a) (Fin.cast (length a).symm i)
  have t : ∀ i, (f i).cost ≤ 3+5*p := fun i => by
    simpa only [length] using (fetch_spec (indices a) (Fin.cast (length a).symm i)).2
  obtain ⟨z,e⟩ := tabulate_spec (Bound.given p) f t
  have bound := (sorting_spec a (List.finRange p)).2
  rw [List.length_finRange] at bound
  constructor
  · exact z.trans (funext fun i => (fetch_spec _ _).1)
  · change 1 + 1 + (sorting a (List.finRange p)).cost + 1 +
      (tabulate (Bound.given p) f).cost ≤ _
    unfold loopCost at e
    nlinarith

def permute (a : Fin p → Fin n) : Result ((Fin p → Fin p) × (Fin p → Fin p)) :=
  let o := sortRun a
  have b : Function.Bijective o.value := by
    rw [(sort_spec a).1]
    exact ⟨order_inj a,order_surj a⟩
  let r := invertRun o.value b
  ⟨(o.value,r.value),1+o.cost+1+r.cost+2⟩

theorem permute_spec (a : Fin p → Fin n) :
    (permute a).value.1 = order a ∧
    (∀ i, (permute a).value.1 ((permute a).value.2 i) = i) ∧
    (permute a).cost ≤ 50*(p+1)^2 := by
  unfold permute
  simp only [invert_run]
  refine ⟨(sort_spec _).1,fun i => inverse_hit _ i,?_⟩
  unfold loopCost
  nlinarith [(sort_spec a).2]

end
end FastLDMI.TimeSplit
