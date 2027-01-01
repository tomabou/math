import FastLDMI.Numeric.Tree

/-!
# Terminal parity, the compressed size bound and degree counts

Every terminal away from a vertex belongs to exactly one outgoing branch.
Odd cut sides then give the local parity relation. Summing degree and
terminal inequalities proves the size and small-degree bounds in §3.
-/

namespace FastLDMI.Numeric.Tree

open Finset

variable {T V : Type} [DecidableEq V] {B : Tree T V} {U : Finset T}

def branches (B : Tree T V) (U : Finset T) (v e : V) :=
  U.filter fun i => B.split e v (B.pos i)

theorem Shape.outgoing (s : B.Shape) (U : Finset T) {v : V} (hv : v ∈ B.verts) :
    B.number U v + ∑ e ∈ B.incident v, (B.branches U v e).card = U.card := by
  have eq : (∑ e ∈ B.incident v, (B.branches U v e).card) =
      (U.filter (fun i => B.pos i ≠ v)).card := by
    simp only [branches, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases h : B.pos i = v
    · simp [h,split]
    obtain ⟨e,⟨he,touch,sep⟩,uniq⟩ := s.route v hv _ (s.placed i) (Ne.symm h)
    rw [sum_eq_single_of_mem e ((B.mem_incident v e).mpr ⟨he,touch⟩),if_pos sep,if_pos h]
    intro f hf ne
    have m := (B.mem_incident _ _).mp hf
    exact if_neg (fun k => ne (uniq f ⟨m.1,m.2,k⟩))
  rw [eq]
  exact card_filter_add_card_filter_not (s:=U) (fun i => B.pos i = v)

omit [DecidableEq V] in
theorem branches_odd (even : U.card % 2 = 0) (odd : B.OddCuts U)
    (pos : B.Positive) (v e : V) (he : e ∈ B.edges) :
    (B.branches U v e).card % 2 = 1 := by
  have h := odd e he (pos e he)
  cases eq : B.side e v with
  | false =>
    have f : B.branches U v e = U.filter (fun i => B.side e (B.pos i)) := by
      ext i
      simp [branches,split,eq]
    rwa [f]
  | true =>
    have f : B.branches U v e = U.filter (fun i => ¬ B.side e (B.pos i) = true) := by
      ext i
      cases y : B.side e (B.pos i) <;> simp [branches, split, eq, y]
    have k := card_filter_add_card_filter_not (s:=U) (fun i => B.side e (B.pos i) = true)
    rw [f]
    omega

private theorem odd_sum {s : Finset V} {f : V → Nat}
    (h : ∀ i ∈ s, f i % 2 = 1) : (∑ i ∈ s, f i) % 2 = s.card % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have e := h i (mem_insert_self ..)
    have k := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi,card_insert_of_notMem hi]
    omega

theorem Shape.parity (s : B.Shape) (even : U.card % 2 = 0) (odd : B.OddCuts U)
    (pos : B.Positive) : B.Parity U := by
  intro v hv
  have h := s.outgoing U hv
  have e := odd_sum (s:=B.incident v) (f:=fun e => (B.branches U v e).card)
    (fun e he => branches_odd even odd pos v e ((B.mem_incident _ _).mp he).1)
  dsimp only at e
  unfold degree
  omega

/-- Exactly the properties required at the start of a price move. -/
structure Ready (B : Tree T V) (U : Finset T) : Prop where
  shape : B.Shape
  even : U.card % 2 = 0
  odd : B.OddCuts U
  pos : B.Positive
  reduced : B.Reduced U
  live : 0 < U.card

def small (B : Tree T V) := B.verts.filter fun v => B.degree v ≤ 2

namespace Ready

variable (r : B.Ready U)
include r

theorem parity : B.Parity U := r.shape.parity r.even r.odd r.pos

theorem enough {v : V} (hv : v ∈ B.verts) (small : B.degree v ≤ 2) :
    B.degree v ≤ B.number U v := by
  have h := r.parity v hv
  have e := r.reduced v hv
  omega

theorem linear : B.verts.card ≤ 2 * U.card := by
  by_cases one : B.verts.card = 1
  · have := r.live; omega
  have h : ∀ v ∈ B.verts, 3 ≤ B.degree v + 2 * B.number U v := by
    intro v hv
    have a := r.shape.degree_pos one hv
    have b := r.enough hv
    omega
  have e := sum_le_sum h
  rw [sum_add_distrib,r.shape.sum_degree,← mul_sum,r.shape.sum_number] at e
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at e
  have := r.shape.size
  omega

theorem many_small (many : B.verts.card ≠ 1) :
    B.verts.card ≤ 2 * B.small.card := by
  have h : ∀ v ∈ B.verts, 3 ≤ B.degree v + 2 * (if B.degree v ≤ 2 then 1 else 0) := by
    intro v hv
    have a := r.shape.degree_pos many hv
    split <;> omega
  have e := sum_le_sum h
  rw [sum_add_distrib,r.shape.sum_degree,← mul_sum,← card_filter] at e
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at e
  have := r.shape.size
  unfold small
  omega

end Ready
end FastLDMI.Numeric.Tree
