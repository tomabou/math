import NR15.Root.Two

/-! Counting the *actual intermediate* star uses. In a weighted slot
there is no replacement by another label of equal weight. In an
unweighted slot one use per success is the only a priori bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset
variable {F I J M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {Y : J → Type}
  {a b c : ∀ i, Y i} {u : ∀ i, Y i → M} {rank : ∀ i, Y i → ℕ} {g G z Z : ℕ}
  {H W : Finset J} {owner : I → J} {L : ∀ i, Y i → Finset I} {raw : J → Finset I → M}

def used (rank : ∀ i, Y i → ℕ) (a b : ∀ i, Y i) : Finset J :=
  univ.filter fun i => rank i (a i) < rank i (b i)

@[simp] theorem mem_used {i : J} :
    i ∈ used rank a b ↔ rank i (a i) < rank i (b i) := by simp [used]

theorem Weak.mono (h : Weak rank a b) (i : J) : rank i (a i) ≤ rank i (b i) := by
  rcases h i with e|e
  · exact le_of_eq (congrArg _ e.symm)
  exact e.le

theorem Weak.changed (h : Weak rank a b) {i : J} :
    i ∈ used rank a b ↔ a i ≠ b i := by
  rw [mem_used]
  refine ⟨fun l e => l.ne (congrArg _ e),?_⟩
  intro n
  exact (h i).resolve_left n.symm

def value (rank : ∀ i, Y i → ℕ) (H : Finset J) (a : ∀ i, Y i) :=
  ∑ i ∈ H, rank i (a i)

theorem Weak.scored (h : Weak rank a b) (H : Finset J) :
    value rank H a + (used rank a b ∩ H).card ≤ value rank H b := by
  rw [inter_comm,show H ∩ used rank a b = H.filter (· ∈ used rank a b) by ext; simp,
    show (H.filter (· ∈ used rank a b)).card = ∑ _i ∈ H.filter (· ∈ used rank a b), 1 by simp,
    sum_filter,value,value,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i e
    exact (mem_used.mp e)
  simpa using h.mono i

inductive Walk (rank : ∀ i, Y i → ℕ) (H : Finset J) (a : ∀ i, Y i) :
    (∀ i, Y i) → ℕ → Finset J → ℕ → ℕ → Prop where
  | start : Walk rank H a a 0 ∅ 0 0
  | next {b c : ∀ i, Y i} {g z Z : ℕ} {W : Finset J} :
      Walk rank H a b g W z Z → Weak rank b c →
      Walk rank H a c (g+1) (W ∪ used rank b c)
        (z + (used rank b c ∩ H).card) (Z + (used rank b c).card)

namespace Walk
variable (h : Walk rank H a b g W z Z)
include h

theorem positive {i} (hi : i ∈ W) : 0 < rank i (b i) := by
  induction h with
  | start => simp at hi
  | next _ rise ih =>
    rcases mem_union.mp hi with e|e
    · exact lt_of_lt_of_le (ih e) (rise.mono i)
    exact lt_of_le_of_lt (Nat.zero_le _) (mem_used.mp e)

theorem total : Z ≤ g * W.card := by
  induction h with
  | start => simp
  | @next b c g z Z W _ _ ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left)))
      (card_le_card subset_union_right)

theorem small : z ≤ value rank H b := by
  induction h with
  | start => exact Nat.zero_le _
  | next _ rise ih => exact (Nat.add_le_add_right ih _).trans (rise.scored H)

theorem volume : Z ≤ z + g * (univ \ H).card := by
  induction h with
  | start => simp
  | @next b c g z Z W _ _ ih =>
    have d := card_inter_add_card_sdiff (used rank b c) H
    have sub := card_le_card (sdiff_subset_sdiff (subset_univ (used rank b c)) (Subset.refl H))
    rw [Nat.succ_mul]
    omega

theorem charged (dict : Dictionary F owner raw u L rank)
    (pay : ∀ i y, 0 < rank i y → (L i y).Nonempty) :
    W.card ≤ (join owner L b).card := by
  rw [← sum_piece_card owner]
  calc
    _ = ∑ _i ∈ W, 1 := by simp
    _ ≤ ∑ i ∈ W, (piece owner i (join owner L b)).card := by
      refine sum_le_sum fun i hi => ?_
      rw [dict.split]
      exact card_pos.mpr (pay _ _ (h.positive hi))
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem weighted (dict : Dictionary F owner raw u L rank)
    (exact_cost : ∀ i ∈ H, ∀ y, rank i y = (L i y).card) :
    z ≤ (join owner L b).card := by
  apply h.small.trans
  rw [← sum_piece_card owner]
  unfold value
  calc
    _ = ∑ i ∈ H, (piece owner i (join owner L b)).card :=
      sum_congr rfl fun i hi => by rw [dict.split,exact_cost _ hi]
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

end Walk

theorem Steps.tracks {r : ℕ} {S U : Selection r} {T : Selection r → (J → M) → F}
    (s : Steps T u rank S U b g) (H : Finset J) :
    ∃ a W z Z, Walk rank H a b g W z Z := by
  induction s with
  | start => exact ⟨_,_,_,_,.start⟩
  | next _ _ _ r _ _ ih =>
    obtain ⟨_,_,_,_,w⟩ := ih
    exact ⟨_,_,_,_,w.next r⟩

end NR15.Root.Slots
