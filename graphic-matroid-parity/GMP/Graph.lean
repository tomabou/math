import UMP.AugmentSpan
import Mathlib.Algebra.Field.ZMod

/-!
# Labelled graphic parity and the binary incidence matrix

Each position `(p,b)` has its own label. The two endpoint slots may coincide,
and distinct positions can have the same endpoints. The forest criterion here
is the leaf criterion on *every* nonempty subfamily. In particular, a loop has
degree two and a pair of parallel edges has no leaf.

The proof of `forest_iff_independent` keeps all vertex rows. For the harder
direction it deletes one touched row locally, since the sum of the rows is
zero, and counts the columns that can remain independent.
-/

namespace GMP

open Finset

/-- An undirected multigraph whose edge positions are already partitioned into pairs. -/
structure Instance (V P : Type*) where
  edge : P × Bool → V × V

namespace Instance

variable {V P : Type*}

/-- Selecting a pair always selects both of its labelled positions. -/
def positions (J : Finset P) : Finset (P × Bool) :=
  J ×ˢ (univ : Finset Bool)

@[simp] theorem mem_positions {J : Finset P} {e : P × Bool} :
    e ∈ positions J ↔ e.1 ∈ J := by
  simp [positions]

@[simp] theorem card_positions (J : Finset P) : (positions J).card = 2 * J.card := by
  simp [positions, Nat.mul_comm]

variable [DecidableEq V] (G : Instance V P)

/-- Endpoint multiplicity. A loop contributes two at its vertex. -/
def endsAt (e : P × Bool) (v : V) : ℕ :=
  (if (G.edge e).1 = v then 1 else 0) + (if (G.edge e).2 = v then 1 else 0)

/-- Degree counts both slots of each edge. -/
def degree (S : Finset (P × Bool)) (v : V) : ℕ :=
  ∑ e ∈ S, G.endsAt e v

/-- Every nonempty subfamily has a degree-one vertex. -/
def Forest (S : Finset (P × Bool)) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ v, G.degree T v = 1

/-- The objective is to maximize the *number of pairs* in this predicate. -/
def Feasible (J : Finset P) : Prop := G.Forest (positions J)

def Maximum (J : Finset P) : Prop :=
  G.Feasible J ∧ ∀ T, G.Feasible T → T.card ≤ J.card

theorem feasible_empty : G.Feasible ∅ := by
  intro T hT hn
  simp [positions] at hT
  exact (hn.ne_empty hT).elim

theorem feasible_subset {J K : Finset P} (h : G.Feasible J) (hK : K ⊆ J) :
    G.Feasible K := by
  intro T hT hn
  exact h T (fun e he => mem_positions.mpr (hK (mem_positions.mp (hT he)))) hn

/-- The binary incidence column of one labelled edge. -/
def incidence (e : P × Bool) (v : V) : ZMod 2 :=
  (G.endsAt e v : ZMod 2)

theorem independent_of_forest {S : Finset (P × Bool)} (h : G.Forest S) :
    LinearIndepOn (ZMod 2) G.incidence (S : Set (P × Bool)) := by
  classical
  apply linearIndepOn_finset_iff.mpr
  intro f hf e he
  by_contra hne
  let T := S.filter (fun x => f x ≠ 0)
  obtain ⟨v, hv⟩ := h T (filter_subset _ _) ⟨e, mem_filter.mpr ⟨he, hne⟩⟩
  have hsum : (G.degree T v : ZMod 2) = 0 := by
    calc
      (G.degree T v : ZMod 2) = ∑ i ∈ T, G.incidence i v := by
        simp only [degree, Nat.cast_sum, incidence]
      _ = ∑ i ∈ S, f i * G.incidence i v := by
        unfold T
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro i _
        by_cases hi : f i = 0
        · simp [hi]
        · have hone : f i = 1 :=
            (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (f i) hi
          simp [hone]
      _ = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hf v
  rw [hv, Nat.cast_one] at hsum
  exact one_ne_zero hsum

variable [Fintype V]

/-- The handshaking identity, including loops. -/
theorem degree_sum (S : Finset (P × Bool)) :
    ∑ v, G.degree S v = 2 * S.card := by
  unfold degree
  rw [sum_comm]
  simp [endsAt, sum_add_distrib, Nat.mul_comm]

theorem incidence_sum (e : P × Bool) : ∑ v, G.incidence e v = 0 := by
  have ht : ∑ v, G.endsAt e v = 2 := by
    simp [endsAt, sum_add_distrib]
  unfold incidence
  rw [← Nat.cast_sum, ht]
  decide

/-- Vertices that occur as endpoints of members of `S`. -/
def touched (S : Finset (P × Bool)) : Finset V :=
  univ.filter (fun v => 0 < G.degree S v)

@[simp] theorem mem_touched {S : Finset (P × Bool)} {v : V} :
    v ∈ G.touched S ↔ 0 < G.degree S v := by
  simp [touched]

theorem incidence_eq_zero_of_not_touched {S : Finset (P × Bool)} {v : V}
    (hv : v ∉ G.touched S) {e : P × Bool} (he : e ∈ S) :
    G.incidence e v = 0 := by
  have hd : G.degree S v = 0 := Nat.eq_zero_of_not_pos (mt (G.mem_touched.mpr) hv)
  have hle : G.endsAt e v ≤ G.degree S v :=
    single_le_sum (f := fun x => G.endsAt x v) (fun _ _ => Nat.zero_le _) he
  unfold incidence
  rw [show G.endsAt e v = 0 by omega, Nat.cast_zero]

/-- All untouched rows and any one further row can be deleted together. -/
theorem independent_erase_row {S : Finset (P × Bool)}
    (h : LinearIndepOn (ZMod 2) G.incidence (S : Set (P × Bool))) (a : V) :
    LinearIndepOn (ZMod 2)
      (fun e (v : ↥((G.touched S).erase a)) => G.incidence e v.val) (S : Set (P × Bool)) := by
  apply linearIndepOn_finset_iff.mpr
  intro f hf
  apply linearIndepOn_finset_iff.mp h f
  let x := ∑ e ∈ S, f e • G.incidence e
  have hx (v : V) (hne : v ≠ a) : x v = 0 := by
    by_cases hv : v ∈ G.touched S
    · simpa only [x, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
        congrFun hf ⟨v, mem_erase.mpr ⟨hne, hv⟩⟩
    · simp only [x, Finset.sum_apply, Pi.smul_apply]
      exact sum_eq_zero fun e he => by
        rw [G.incidence_eq_zero_of_not_touched hv he, smul_zero]
  have hsum : ∑ v, x v = 0 := by
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp [← mul_sum, G.incidence_sum]
  funext v
  change x v = 0
  by_cases hv : v = a
  · subst v
    rwa [sum_eq_single_of_mem a (mem_univ _) (fun w _ hw => hx w hw)] at hsum
  · exact hx v hv

theorem card_lt_touched {S : Finset (P × Bool)} (hne : S.Nonempty)
    (h : LinearIndepOn (ZMod 2) G.incidence (S : Set (P × Bool))) :
    S.card < (G.touched S).card := by
  obtain ⟨e, he⟩ := hne
  let a := (G.edge e).1
  have ha : a ∈ G.touched S := by
    apply G.mem_touched.mpr
    have hp : 0 < G.endsAt e a := by simp [endsAt, a]
    exact hp.trans_le (single_le_sum (f := fun x => G.endsAt x a) (fun _ _ => Nat.zero_le _) he)
  have hdim := (G.independent_erase_row h a).linearIndependent_restrict.fintype_card_le_finrank
  have hle : S.card ≤ ((G.touched S).erase a).card := by
    rw [← Fintype.card_coe S, ← Fintype.card_coe ((G.touched S).erase a)]
    rw [Module.finrank_pi] at hdim
    exact hdim
  exact hle.trans_lt (card_erase_lt_of_mem ha)

theorem forest_of_independent {S : Finset (P × Bool)}
    (h : LinearIndepOn (ZMod 2) G.incidence (S : Set (P × Bool))) : G.Forest S := by
  intro T hT hn
  have hlt := G.card_lt_touched hn (h.mono hT)
  by_contra hnone
  have hsum : 2 * (G.touched T).card ≤ 2 * T.card := by
    calc
      _ = ∑ _v ∈ G.touched T, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ G.touched T, G.degree T v := by
        refine sum_le_sum ?_
        intro v hv
        have hpos := G.mem_touched.mp hv
        have hne : G.degree T v ≠ 1 := fun h => hnone ⟨v, h⟩
        omega
      _ ≤ ∑ v, G.degree T v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := G.degree_sum T
  omega

/-- A finite labelled multigraph is a forest iff its binary columns are independent. -/
theorem forest_iff_independent (S : Finset (P × Bool)) :
    G.Forest S ↔ LinearIndepOn (ZMod 2) G.incidence (S : Set (P × Bool)) :=
  ⟨G.independent_of_forest, G.forest_of_independent⟩

variable {n m : ℕ} (H : Instance (Fin n) (Fin m))

/-- There are `n` vertex rows and `m` real pairs, with no rank hypothesis. -/
def matrix : UMP.PairMatrix (ZMod 2) n m :=
  fun v e => H.incidence e v

theorem feasible_iff_independent (J : UMP.Selection m) :
    H.Feasible J ↔ UMP.Independent H.matrix J := by
  rw [Feasible, H.forest_iff_independent, UMP.Augment.indep_pairSet]
  rfl

theorem maximum_iff_optimal (J : UMP.Selection m) :
    H.Maximum J ↔ UMP.Optimal H.matrix J := by
  simp only [Maximum, UMP.Optimal, H.feasible_iff_independent]

theorem feasible_bound {J : UMP.Selection m} (h : H.Feasible J) :
    2 * J.card ≤ n :=
  ((H.feasible_iff_independent J).mp h).bound

end Instance
end GMP
