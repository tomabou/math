module

public import Delta.Rect
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

/-! Balanced splits and additive depth estimates. -/
@[expose] public section

namespace Delta
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

/-- On the fixed index set of a branch, repeatedly put a remaining
least-shift column first. These are static addresses, independent of
every scalar that has not been tested. -/
theorem first_columns [DecidableEq I] (s : I → ℕ) (k : ℕ) (hk : k ≤ Fintype.card I) :
    ∃ S : Finset I, S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, s i ≤ s j := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨S,hs,hord⟩ := ih (by omega)
    obtain ⟨j,hj,hmin⟩ := exists_min_image Sᶜ s (card_pos.mp (by rw [card_compl, hs]; omega))
    have hj' := mem_compl.mp hj
    refine ⟨insert j S, by rw [card_insert_of_notMem hj', hs], ?_⟩
    intro a ha b hb
    have hnb : b ∉ S := fun h => hb (mem_insert_of_mem h)
    rcases mem_insert.mp ha with rfl|ha
    · exact hmin b (mem_compl.mpr hnb)
    · exact hord a ha b hnb

structure Split (a b n : ℕ) : Prop where
  big : 1 < n
  left : a = n / 2
  right : b = n - n / 2

namespace Split
variable {a b n : ℕ} (h : Split a b n)
include h

theorem sum : a+b=n := by obtain ⟨_,_,_⟩ := h; omega
theorem pos : 1 ≤ a ∧ 1 ≤ b := by obtain ⟨_,_,_⟩ := h; omega
theorem lt : a < n ∧ b < n := by obtain ⟨_,_,_⟩ := h; omega
theorem balance : n ≤ 3*a ∧ n ≤ 3*b := by obtain ⟨_,_,_⟩ := h; omega
theorem depths : Nat.clog 2 a + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 b + 1 ≤ Nat.clog 2 n := by
  have hn := Nat.clog_of_one_lt (b := 2) (by decide) h.big
  obtain ⟨_,_,_⟩ := h
  rw [hn]
  exact ⟨Nat.add_le_add_right (Nat.clog_mono_right _ (by omega)) _,
         Nat.add_le_add_right (Nat.clog_mono_right _ (by omega)) _⟩

theorem cost (p : ℕ) :
    p*a*(Nat.clog 2 a + 1) + p*b*(Nat.clog 2 b + 1) + p*n ≤
    p*n*(Nat.clog 2 n + 1) := by
  calc
    _ ≤ p*a*Nat.clog 2 n + p*b*Nat.clog 2 n + p*n :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.mul_le_mul_left _ h.depths.1) (Nat.mul_le_mul_left _ h.depths.2)) _
    _ = _ := by rw [← h.sum]; ring

end Split

theorem split_columns [DecidableEq I] (s : I → ℕ) (h : 1 < Fintype.card I) :
    ∃ S : Finset I, Split (Fintype.card S) (Fintype.card {i // i ∉ S}) (Fintype.card I) ∧
      ∀ i : S, ∀ j : {j // j ∉ S}, s i ≤ s j := by
  obtain ⟨S,hs,ho⟩ := first_columns s (Fintype.card I / 2) (by omega)
  refine ⟨S, ⟨h, (Fintype.card_coe S).trans hs, ?_⟩, fun i j => ho _ i.property _ j.property⟩
  rw [Fintype.card_subtype_compl]
  have hc : Fintype.card {i // i ∈ S} = S.card := Fintype.card_coe S
  rw [hc,hs]

end
end Delta
