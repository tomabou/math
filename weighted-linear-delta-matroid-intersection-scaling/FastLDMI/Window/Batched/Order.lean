import FastLDMI.Window.Batched.Stack

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}
open Arms.Dag
variable {V : Type} [DecidableEq V] {j i : V}
variable {a b₀ : Line V K} {l r₀ : List (Line V K)} {v : Axis V}

/-- Process small scopes first. Each larger scope contains or misses
any previous scope, so stable partition preserves earlier intervals. -/
def arrange (v : Axis V) : List (Line V K) → Result (List V)
  | [] => ⟨v.indices,steps [.read,.jump,.read]⟩
  | a::l =>
    let x := arrange v l
    let r := OrderTape.select false a.zone x.value []
    let y := OrderTape.select true a.zone x.value r.val
    ⟨y.val,x.cost+r.time+y.time+steps [.read,.read,.jump,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.write]⟩

theorem ordered (v : Axis V) (l : List (Line V K)) :
    (arrange v l).value.Perm v.indices ∧
    (arrange v l).cost ≤ 3+l.length*(20+v.len*66) := by
  induction l with
  | nil => simp [arrange,steps]
  | cons a l ih =>
    let x := (arrange v l).value
    let r := OrderTape.select false a.zone x []
    have p : x.length = v.len := ih.1.length_eq
    have e := OrderTape.select_time false a.zone x []
    have y := OrderTape.select_time true a.zone x r.val
    rw [p] at e y
    refine ⟨?_,?_⟩
    · simp only [arrange,OrderTape.select_val,List.append_nil]
      exact (OrderTape.permutation _ _).trans ih.1
    simp only [arrange,steps,List.length_nil,List.length_cons,Nat.succ_mul]
    unfold r x at *
    omega

omit [Field K] in
theorem intervals (v : Axis V) (h : l.Pairwise (fun a b => Refines b a)) :
    ∀ a ∈ l, OrderTape.Interval (arrange v l).value a.zone := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨m,u⟩ := List.pairwise_cons.mp h
    have w : (arrange v (a::l)).value = OrderTape.sortBy a.zone (arrange v l).value := by
      simp [arrange,OrderTape.select_val,OrderTape.sortBy]
    intro b p
    rw [w]
    rcases List.mem_cons.mp p with rfl | k
    · exact OrderTape.sorted _ _
    exact OrderTape.retain (ih u b k) (m _ k)

def permutation (v : Axis V) (l : List (Line V K)) : Result (V ≃ Fin v.len) :=
  let x := arrange v l
  let y := OrderTape.arrays v x.value (ordered v l).1
  ⟨y.val,x.cost+y.time+steps [.read,.read,.read,.read,.write]⟩

theorem perm_time (v : Axis V) (w : l.length ≤ 10*(v.len+1)) :
    (permutation v l).cost ≤ 1000*(v.len+1)^2 := by
  have x := (ordered v l).2
  have y := OrderTape.arrays_time v _ (ordered v l).1
  simp only [permutation,steps,List.length_cons,List.length_nil]
  nlinarith [Nat.mul_le_mul_right v.len w]

end Batched

end
end FastLDMI.Gliding
