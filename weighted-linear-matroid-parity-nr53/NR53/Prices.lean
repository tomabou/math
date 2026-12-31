import NR53.Flips
import NR53.Digits

/-! W.2. For nested residual sets S ⊇ T the crossing term is exactly
Φ(S ∖ T). The two-argument representation also works for incomparable
residual sets, as needed when comparing two different tight answers. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {r p e : ℕ}

structure Prices (r e : ℕ) where
  price : Fin r → ℤ
  side : Fin e → Selection r
  len : Fin e → ℕ

namespace Prices

def parity (S C : Selection r) : ℕ := (S ∩ C).card % 2

def crosses (D : Prices r e) (S T : Selection r) (i : Fin e) : ℤ :=
  if parity S (D.side i) = parity T (D.side i) then 0 else (D.len i : ℤ)

def between (D : Prices r e) (S T : Selection r) : ℤ := ∑ i, D.crosses S T i

def total (D : Prices r e) : ℤ := ∑ i, (D.len i : ℤ)

def oddSides (D : Prices r e) (S : Selection r) : Prop :=
  ∀ i, D.len i ≠ 0 → parity S (D.side i) = 1

variable {D : Prices r e} {S T U : Selection r}

theorem parity_sub (h : T ⊆ S) (C : Selection r) :
    parity S C = parity T C ↔ parity (S \ T) C = 0 := by
  have sub : T ∩ C ⊆ S ∩ C := inter_subset_inter h (Subset.refl _)
  have eq : S \ T ∩ C = (S ∩ C) \ (T ∩ C) := by
    ext i
    simp only [mem_inter,mem_sdiff]
    tauto
  have := card_sdiff_add_card_eq_card sub
  unfold parity
  rw [eq]
  omega

theorem between_sub (D : Prices r e) (h : T ⊆ S) :
    D.between S T = ∑ i, if parity (S \ T) (D.side i) = 0 then 0 else (D.len i : ℤ) := by
  simp only [between,crosses,parity_sub h]

theorem crosses_nonneg (D : Prices r e) (S T : Selection r) (i : Fin e) :
    0 ≤ D.crosses S T i := by unfold crosses; split <;> omega

theorem nonneg (D : Prices r e) (S T : Selection r) : 0 ≤ D.between S T :=
  sum_nonneg (fun i _ => D.crosses_nonneg S T i)

@[simp] theorem between_self (D : Prices r e) (S : Selection r) : D.between S S = 0 := by
  simp [between,crosses]

theorem between_empty (h : D.oddSides S) : D.between S ∅ = D.total := by
  apply sum_congr rfl
  intro i _
  by_cases hi : D.len i = 0
  · simp [crosses,hi]
  · have hz : parity (∅ : Selection r) (D.side i) = 0 := by simp [parity]
    simp [crosses,h i hi,hz]

theorem zero_iff : D.between S T = 0 ↔
    ∀ i, D.len i ≠ 0 → parity S (D.side i) = parity T (D.side i) := by
  rw [between,sum_eq_zero_iff_of_nonneg (fun i _ => D.crosses_nonneg S T i)]
  constructor
  · intro h i hi
    by_contra ne
    have a := h i (mem_univ i)
    simp [crosses,ne,hi] at a
  · intro h i _
    by_cases hi : D.len i = 0
    · simp [crosses,hi]
    · simp [crosses,h i hi]

theorem replace_start (h : D.between S T = 0) (U : Selection r) :
    D.between S U = D.between T U := by
  apply sum_congr rfl
  intro i _
  by_cases hi : D.len i = 0
  · simp [crosses,hi]
  · simp only [crosses,zero_iff.mp h i hi]

theorem keep_odd (h : D.oddSides S) (z : D.between S T = 0) : D.oddSides T :=
  fun i hi => (zero_iff.mp z i hi).symm.trans (h i hi)

theorem parity_piece {L : Type} [Fintype L] [DecidableEq L]
    (a : Fin r → L) (S T C : Selection r)
    (h : ∀ k, parity S C = parity (swapPart a k S T) C) :
    parity S C = parity T C := by
  have eq (k : L) : swapPart a k S T ∩ C = swapPart a k (S ∩ C) (T ∩ C) := by
    ext i
    simp only [mem_swapPart,mem_inter]
    tauto
  have hsum : Even (∑ k, ((piece a k (S ∩ C)).card + (piece a k (T ∩ C)).card)) := by
    apply even_sum
    intro k _
    have hh := h k
    unfold parity at hh
    rw [eq] at hh
    have := card_swap a k (S ∩ C) (T ∩ C)
    rw [Nat.even_iff]
    omega
  rw [sum_add_distrib,sum_piece_card,sum_piece_card,Nat.even_iff] at hsum
  unfold parity
  omega

/-- Every cut separating the endpoints changes in at least one block.
No disjointness between the cuts themselves is needed. -/
theorem between_le_parts {L : Type} [Fintype L] [DecidableEq L]
    (D : Prices r e) (a : Fin r → L) (S T : Selection r) :
    D.between S T ≤ ∑ k, D.between S (swapPart a k S T) := by
  unfold between
  rw [sum_comm (s := (univ : Finset L))]
  apply sum_le_sum
  intro i _
  by_cases h : parity S (D.side i) = parity T (D.side i)
  · rw [crosses,ite_eq_left h]
    exact sum_nonneg (fun k _ => D.crosses_nonneg _ _ _)
  · have hn := mt (parity_piece a S T (D.side i)) h
    obtain ⟨k,hk⟩ := not_forall.mp hn
    have eq : D.crosses S T i = D.crosses S (swapPart a k S T) i := by
      simp [crosses,h,hk]
    exact eq.le.trans (single_le_sum (f := fun l => D.crosses S (swapPart a l S T) i)
      (fun l _ => D.crosses_nonneg _ _ _) (mem_univ k))

end Prices

variable {F : Type} [Field F] {A : Mat F r p} {w : Fin p → ℤ}
  {D : Prices r e} {J K H : Selection p} {S T U : Selection r}

def potential (w : Fin p → ℤ) (D : Prices r e) (J : Selection p) (S : Selection r) :=
  cost w J + cost D.price S + D.total

def slack (w : Fin p → ℤ) (D : Prices r e) (J : Selection p) (S : Selection r)
    (K : Selection p) (T : Selection r) : ℤ :=
  potential w D K T - potential w D J S

structure Feasible (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (J : Selection p) (S : Selection r) : Prop where
  basis : Completed A J S
  odd : D.oddSides S
  lower : ∀ K T, T ⊆ S → Completed A K T → D.between S T ≤ slack w D J S K T

structure Tight (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (J : Selection p) (S : Selection r) (K : Selection p) (T : Selection r) : Prop where
  basis : Completed A K T
  sub : T ⊆ S
  exactCost : slack w D J S K T = 0

theorem slack_formula (h : T ⊆ S) :
    slack w D J S K T = cost w K - cost w J - cost D.price (S \ T) := by
  have k : cost D.price (S \ T) + cost D.price T = cost D.price S :=
    sum_sdiff h
  unfold slack potential
  omega

theorem slack_sum {L : Type} [Fintype L] [DecidableEq L]
    (w : Fin p → ℤ) (D : Prices r e) (c : Fin p → L) (a : Fin r → L)
    (J K : Selection p) (S T : Selection r) :
    ∑ k, slack w D J S (swapPart c k J K) (swapPart a k S T) = slack w D J S K T := by
  have eq (L M) : slack w D J S L M =
      (cost w L - cost w J) + (cost D.price M - cost D.price S) := by
    unfold slack potential
    omega
  simp only [eq,cost,sum_add_distrib,sum_swap_delta]

theorem local_to_global (x : Completed A J S) (od : D.oddSides S)
    (check : ∀ K T, T ⊆ S → Completed A K T → (S \ T).card = 0 ∨ (S \ T).card = 2 →
      D.between S T ≤ slack w D J S K T) : Feasible A w D J S := by
  refine ⟨x,od,?_⟩
  intro K T sub y
  obtain ⟨P⟩ := partition_exists x y
  rw [← slack_sum w D P.pair P.unit J K S T]
  apply (D.between_le_parts P.unit S T).trans
  apply sum_le_sum
  intro k _
  apply check _ _ _ (P.step k)
  · have hs : swapPart P.unit k S T ⊆ S := by
      rw [swap_of_subset _ _ sub]
      exact sdiff_subset
    have h2 := (P.step k).2
    have hx := x.2
    have hc := card_sdiff_add_card_eq_card hs
    have le : (S \ swapPart P.unit k S T).card ≤ 2 := by
      rw [sdiff_swap]
      exact le_trans (card_le_card (filter_subset_filter _ sdiff_subset)) (by
        have := P.width k
        exact (Nat.le_add_right _ _).trans this)
    omega
  · rw [swap_of_subset _ _ sub]
    exact sdiff_subset

namespace Feasible

theorem tight_zero (h : Feasible A w D J S) (t : Tight A w D J S K T) :
    D.between S T = 0 :=
  le_antisymm ((h.lower _ _ t.sub t.basis).trans t.exactCost.le) (D.nonneg _ _)

theorem exchange (h : Feasible A w D J S) (t : Tight A w D J S K T) :
    Feasible A w D K T := by
  have z := h.tight_zero t
  refine ⟨t.basis,Prices.keep_odd h.odd z,?_⟩
  intro H U sub y
  rw [← Prices.replace_start z]
  have le := h.lower _ _ (Subset.trans sub t.sub) y
  have := t.exactCost
  unfold slack at *
  omega

theorem fixed (h : Feasible A w D J S) (y : Completed A K S) :
    cost w J ≤ cost w K := by
  have le := h.lower _ _ (Subset.refl _) y
  rw [Prices.between_self] at le
  unfold slack potential at le
  omega

theorem bound (h : Feasible A w D J S) (y : Completed A K ∅) :
    potential w D J S ≤ cost w K := by
  have le := h.lower _ _ (empty_subset _) y
  rw [Prices.between_empty h.odd,slack_formula (empty_subset _),sdiff_empty] at le
  unfold potential
  omega

theorem final_minimum (h : Feasible A w D J ∅) :
    Completed A J ∅ ∧ ∀ K, Completed A K ∅ → cost w J ≤ cost w K :=
  ⟨h.basis,fun _ y => h.fixed y⟩

end Feasible
end NR53
