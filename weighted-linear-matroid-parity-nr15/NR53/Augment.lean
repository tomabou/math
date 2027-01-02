import NR53.PairPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! F.3. The comparison solution is extended with its own units. Return
exchanges can lose at most two units in the opposite direction. Thus the
net change already forces enough disjoint forward augmentations. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F L : Type} [Field F] {p r : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r}

def distance {I : Type} [DecidableEq I] (s t : Finset I) : ℕ :=
  (s \ t).card + (t \ s).card

theorem distance_card {I : Type} [DecidableEq I] (s t : Finset I) :
    distance s t + 2*(s ∩ t).card = s.card + t.card := by
  unfold distance
  have := card_sdiff_add_card_inter s t
  have h := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h
  omega

theorem distance_self {I : Type} [DecidableEq I] (s : Finset I) :
    distance s s = 0 := by simp [distance]

theorem distance_triangle {I : Type} [DecidableEq I] (x y z : Finset I) :
    distance x z ≤ distance x y + distance y z := by
  have bound (a b c : Finset I) : (a \ c).card ≤ (a \ b).card + (b \ c).card := by
    have sub : a \ c ⊆ (a \ b) ∪ (b \ c) := by
      intro i
      simp only [mem_sdiff,mem_union]
      tauto
    exact (card_le_card sub).trans (card_union_le _ _)
  have := bound x y z
  have := bound z y x
  unfold distance
  omega

/-- An augmentation relative to a separately certified current basis. -/
def Augment (A : Mat F r p) (_J : Selection p) (S : Selection r)
    (K : Selection p) (T : Selection r) : Prop :=
  Completed A K T ∧ T ⊆ S ∧ (S \ T).card = 2

theorem Augment.gain (x : Completed A J S) (h : Augment A J S K T) : K.card = J.card + 1 := by
  have := x.2
  have := h.1.2
  have := h.2.2
  have := card_sdiff_add_card_eq_card h.2.1
  omega

theorem Augment.length (x : Completed A J S) (h : Augment A J S K T) :
    distance J K = 2*(J \ K).card + 1 ∧ distance J K + 1 = 2*(K \ J).card := by
  have := h.gain x
  have := card_sdiff_add_card_inter J K
  have t := card_sdiff_add_card_inter K J
  rw [inter_comm K J] at t
  unfold distance
  omega

def Lower (A : Mat F r p) (J : Selection p) (S : Selection r) (d : ℕ) : Prop :=
  ∀ K T, Augment A J S K T → d ≤ distance J K

namespace Partition
variable [DecidableEq L] (P : Partition A J K S T L)

def next (k : L) := swapPart P.pair k J K
def rest (k : L) := swapPart P.unit k S T
def forward [Fintype L] := univ.filter (fun k => (piece P.unit k S).card = 2)

theorem gain_equation (x : Completed A J S) (k : L) :
    2*(P.next k).card + (piece P.unit k T).card =
      2*J.card + (piece P.unit k S).card := by
  have := x.2
  have := (P.step k).2
  have := card_swap P.unit k S T
  unfold next
  omega

theorem singleton_cases (x : Completed A J S) (k : L) :
    ((piece P.unit k S).card = 2 ∧ (piece P.unit k T).card = 0) ∨
    ((piece P.unit k S).card = 0 ∧ (piece P.unit k T).card = 2) ∨
    (piece P.unit k S).card = (piece P.unit k T).card := by
  have := P.gain_equation x k
  have := P.width k
  omega

variable [Fintype L]

theorem forward_count (x : Completed A J S) (y : Completed A K T) :
    K.card ≤ J.card + P.forward.card := by
  have h k : (piece P.unit k S).card ≤ (piece P.unit k T).card +
      2 * (if (piece P.unit k S).card = 2 then 1 else 0) := by
    have := P.singleton_cases x k
    split <;> omega
  have g := sum_le_sum (s := univ) (fun k _ => h k)
  simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,sum_piece_card] at g
  have := x.2
  have := y.2
  unfold forward
  omega

theorem augment {k : L} (hk : k ∈ P.forward) :
    Augment A J S (P.next k) (P.rest k) := by
  have hs := (mem_filter.mp hk).2
  have b := P.width k
  have ht : piece P.unit k T = ∅ := card_eq_zero.mp (by omega)
  have eq : P.rest k = S \ piece P.unit k S := by
    unfold rest swapPart
    rw [ht,union_empty]
    ext i
    simp
    tauto
  refine ⟨P.step k,?_,?_⟩
  · rw [eq]
    exact sdiff_subset
  · have he : S \ (S \ piece P.unit k S) = piece P.unit k S := by
      ext i
      simp
    rw [eq,he,hs]

theorem row_budget (x : Completed A J S) :
    ∑ k ∈ P.forward, (distance J (P.next k) + 1) ≤ 2*(K \ J).card := by
  calc
    _ = ∑ k ∈ P.forward, 2*(piece P.pair k (K \ J)).card := by
      apply sum_congr rfl
      intro k hk
      rw [((P.augment hk).length x).2,next,swap_sdiff]
    _ ≤ ∑ k, 2*(piece P.pair k (K \ J)).card :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum,sum_piece_card]

end Partition

theorem comparison (x : Completed A J S) (y : Free A K) {d : ℕ} (h : Lower A J S d) :
    (K.card-J.card)*(d+1) ≤ 2*(K \ J).card ∧ 2*(K \ J).card ≤ r := by
  obtain ⟨T,hT⟩ := y.complete
  obtain ⟨P⟩ := partition_exists x hT
  constructor
  · have le : K.card-J.card ≤ P.forward.card := by have := P.forward_count x hT; omega
    calc
      _ ≤ P.forward.card * (d+1) := Nat.mul_le_mul_right _ le
      _ = ∑ _ ∈ P.forward, (d+1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ k ∈ P.forward, (distance J (P.next k)+1) := by
        exact sum_le_sum (fun _ hk => Nat.add_le_add_right (h _ _ (P.augment hk)) _)
      _ ≤ _ := P.row_budget x
  · exact le_trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)) y.card_le

theorem maximum_of_no_augment (x : Completed A J S)
    (stop : ∀ K T, ¬ Augment A J S K T) : ∀ K, Free A K → K.card ≤ J.card := by
  intro K hK
  have lo : Lower A J S r := fun K T hz => (stop K T hz).elim
  have h := comparison x hK lo
  by_contra! bad
  have le : 1 ≤ K.card-J.card := by omega
  have := Nat.mul_le_mul_right (r+1) le
  omega

theorem endpoint_lower (x : Completed A J S) (y : Free A K) {d : ℕ}
    (h : Lower A J S d) :
    (K.card-J.card)*d ≤ distance J K := by
  have lo := (comparison x y h).1
  rw [Nat.mul_add,Nat.mul_one] at lo
  have := card_sdiff_add_card_inter J K
  have e := card_sdiff_add_card_inter K J
  rw [inter_comm K J] at e
  unfold distance
  omega

end NR53
