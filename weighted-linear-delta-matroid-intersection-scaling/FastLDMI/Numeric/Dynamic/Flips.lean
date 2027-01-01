import FastLDMI.Numeric.Dispatch.Payment

/-!
# Real flips in a partially observed interval

A saved bit and a provisional bit under a pending exchange can differ.
The estimates below apply to the saved bits, which change only when an
exchange is actually opened. The per-coordinate potential clears on a
noncandidate flip. Its initial sum is at most the number of real pairs.
-/

open Finset LDMI
open scoped symmDiff

namespace FastLDMI.Numeric.Dynamic

open Scaling

variable {I T K : Type} [Fintype I]

def changed (x y : I → Mark) :=
  ∑ i, if (x i).z = (y i).z then 0 else 1

theorem changed_triangle (x y z : I → Mark) :
    changed x z ≤ changed x y + changed y z := by
  unfold changed
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  split_ifs <;> omega

@[simp] theorem changed_refl (x : I → Mark) : changed x x = 0 := by simp [changed]

variable [DecidableEq I]

theorem changed_note (x : Snapshot T I) (i : I) :
    changed x.marks (x.note i).marks ≤ x.rises i + x.falls i := by
  rw [changed,sum_eq_single i]
  · simp only [Snapshot.note,Function.update_self,Snapshot.note_charge]
    unfold Mark.update
    split <;> simp
    split_ifs <;> omega
  · intro j _ ne
    simp [Snapshot.note, ne]
  · simp

theorem changed_bound [DecidableEq T] {b : I → ℤ} {x y : Snapshot T I} {q : Bill}
    (p : Snapshot.Interval b x y q) :
    changed x.marks y.marks ≤ q.up + q.down := by
  induction p with
  | empty => simp
  | move _ h _ _ _ _ _ ih =>
    rw [h] at ih
    exact ih
  | exchange _ h _ _ _ _ ih =>
    rw [h] at ih
    exact ih
  | @note x i z a _ ih =>
    have k := changed_note x i
    have h := changed_triangle x.marks (x.note i).marks z.marks
    simp only [Bill.note]
    omega

def flips (u v : Finset I) :=
  ∑ i, if Bits.flag u i = Bits.flag v i then 0 else 1

def debt (x : I → Mark) (u : Finset I) :=
  ∑ i, if (x i).fresh (Bits.flag u i) then 1 else 0

def candidate (x : I → Mark) (u v : Finset I) :=
  univ.filter fun i => Bits.flag u i ≠ Bits.flag v i ∧ (x i).fresh (Bits.flag v i)

theorem debt_bound (x : I → Mark) (u : Finset I) : debt x u ≤ Fintype.card I := by
  unfold debt
  calc
    _ ≤ ∑ _ : I, (1 : ℕ) := by
      refine sum_le_sum ?_
      intro i _
      split <;> omega
    _ = _ := by simp

theorem card_bits (s : Finset I) : s.card = ∑ i : I, if i ∈ s then (1 : ℕ) else 0 := by
  rw [← card_filter]
  simp

theorem flips_eq (u v : Finset I) : flips u v = (u ∆ v).card := by
  unfold flips
  rw [card_bits]
  apply sum_congr rfl
  intro i _
  simp only [Bits.flag,mem_symmDiff]
  by_cases hi : i ∈ u <;> by_cases hj : i ∈ v <;> simp [hi,hj]

theorem candidate_bound {x y : I → Mark} {u v : Finset I} {P : Finset I}
    (sub : P ⊆ candidate x u v)
    (seen : ∀ i ∈ P, y i = (x i).update (Bits.flag v i)) :
    P.card ≤ changed x y := by
  unfold changed
  rw [card_bits]
  refine sum_le_sum ?_
  intro i _
  by_cases h : i ∈ P
  · have f := (mem_filter.mp (sub h)).2.2
    rw [seen i h]
    simp only [Mark.update,f,h,if_true]
    split_ifs <;> omega
  · simp [h]

theorem flip_bit (a b : Bool) (x y : Mark) (h : y = x ∨ y.seen = some b) :
    (if a = b then 0 else 1) + (if y.fresh b then 1 else 0) ≤
      (if x.fresh a then 1 else 0) + 2*(if a ≠ b ∧ x.fresh b then 1 else 0) := by
  rcases h with rfl|same
  · cases a <;> cases b <;> cases e : y.seen with
    | none => simp [Mark.fresh, e]
    | some p => cases p <;> simp [Mark.fresh, e]
  · cases a <;> cases b <;> cases e : x.seen with
    | none => simp [Mark.fresh, e,same]
    | some p => cases p <;> simp [Mark.fresh, e,same]

theorem flip_payment {x y : I → Mark} {u v : Finset I}
    (h : ∀ i, y i = x i ∨ (y i).seen = some (Bits.flag v i)) :
    flips u v + debt y v ≤ debt x u + 2 * (candidate x u v).card := by
  unfold flips debt candidate
  rw [card_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => flip_bit _ _ _ _ (h i)

end FastLDMI.Numeric.Dynamic
