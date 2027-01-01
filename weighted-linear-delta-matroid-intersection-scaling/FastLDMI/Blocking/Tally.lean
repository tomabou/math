import FastLDMI.Blocking.Timber

/-!
Summation over a sparse edge list with its original multiplicities.
The sum of shorter support lengths is bounded by total column mass:
at each height the edges at that height form an induced sublist.
-/

namespace FastLDMI.Blocking.Forest
open Finset

variable {X E W : Type}

def tally (L : List E) (w : E → ℕ) := (L.map w).sum

@[simp] theorem tally_nil (w : E → ℕ) : tally [] w = 0 := rfl
@[simp] theorem tally_cons (e : E) (L : List E) (w : E → ℕ) :
    tally (e::L) w = w e + tally L w := rfl

theorem tally_add (L : List E) (u v : E → ℕ) :
    tally L (fun i => u i + v i) = tally L u + tally L v := List.sum_map_add

theorem tally_mono {L : List E} {u v : E → ℕ} (h : ∀ i ∈ L, u i ≤ v i) :
    tally L u ≤ tally L v := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    rw [List.forall_mem_cons] at h
    exact Nat.add_le_add h.1 (ih h.2)

theorem tally_const (L : List E) (c : ℕ) : tally L (fun _ => c) = c * L.length := by
  induction L <;> simp [*,mul_add,add_comm]

theorem tally_mul (L : List E) (c : ℕ) (w : E → ℕ) :
    tally L (fun i => c * w i) = c * tally L w := by
  induction L <;> simp [*,mul_add]

theorem tally_sum (L : List E) (s : Finset X) (w : E → X → ℕ) :
    tally L (fun i => ∑ j ∈ s, w i j) = ∑ j ∈ s, tally L fun i => w i j := by
  induction L <;> simp [*,sum_add_distrib]

theorem tally_bool (L : List E) (p : E → Prop) [DecidablePred p] :
    tally L (fun i => if p i then 1 else 0) = (L.filter fun i => decide (p i)).length := by
  induction L with
  | nil => rfl
  | cons i L ih => by_cases h : p i <;> simp [h,ih,add_comm]

theorem tally_nodup [Fintype E] [DecidableEq E] {L : List E} (h : L.Nodup) (w : E → ℕ) :
    tally L w ≤ ∑ i, w i := by
  rw [tally,← List.sum_toFinset w h]
  exact sum_le_sum_of_subset (subset_univ _)

variable [Fintype X] {L : List (Branch X W)}

theorem Induced.length (h : Induced L) : L.length ≤ Fintype.card X :=
  (h L (List.Sublist.refl _) univ (by simp)).trans (card_univ.le)

theorem height_sum {a n : ℕ} (le : a ≤ n) :
    ∑ k ∈ range n, (if k < a then 1 else 0) = a := by
  have e : (range n).filter (· < a) = range a := by ext k; simp; omega
  simp [sum_boole,e]

def weight (D : X → ℕ) (e : Branch X W) := min (D e.1.1) (D e.1.2)

theorem Induced.tally_le (h : Induced L) (D : X → ℕ) :
    tally L (weight D) ≤ ∑ x, D x := by
  let N := ∑ x, D x
  have high (x) : D x ≤ N := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have bound (e : Branch X W) : weight D e ≤ N := (min_le_left _ _).trans (high e.1.1)
  have eq (k : ℕ) :
      tally L (fun e => if k < weight D e then 1 else 0) ≤
      ∑ x, (if k < D x then 1 else 0) := by
    rw [tally_bool,sum_boole,Nat.cast_id]
    apply h _ List.filter_sublist
    intro e he
    have g := of_decide_eq_true (List.mem_filter.mp he).2
    simp [weight] at g
    simp [g.1,g.2]
  have a : tally L (weight D) = ∑ k ∈ range N,
      tally L (fun e => if k < weight D e then 1 else 0) := by
    rw [← tally_sum]
    simp_rw [height_sum (bound _)]
  rw [a]
  refine (sum_le_sum fun k _ => eq k).trans ?_
  rw [sum_comm]
  simp_rw [height_sum (high _)]
  exact le_rfl

end FastLDMI.Blocking.Forest
