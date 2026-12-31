import Rank2.Large.ColourCost
import Rank2.Large.Kernels
import Rank2.Large.Interface

/-! Uniform entry point for the colouring routine, including the
empty set or zero colours. The current matrix is returned unchanged. -/
set_option autoImplicit false
set_option exponentiation.threshold 2000
noncomputable section
namespace Rank2.Large.Paint

open Flow Finset
variable {q n : ℕ} {I E : Type} [Fintype I] [Online.Address I] [Fintype E] [Online.Numbered E] [Online.Address E] [DecidableEq I] [DecidableEq E]

abbrev Solver (I E : Type) (n : ℕ) :=
  Finset E → Flow (Mat I E) (Mat I E) (Masks n E)

def error (q : ℕ) := 2*q^288

def peak (q b : ℕ) := turnH (q^403) (q^404) (storeH (q^403) b)

def Sound (q : ℕ) (p : Solver I E n) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ) (A : Matrix I E K)
      (S : Finset E), Small g b A →
    ∃ J B, Near (cols A) S (error q) J B ∧
      Holds (p S) (height g) A A (J,B) (q^1093) (peak q b)

structure Dimensions (q : ℕ) (I E : Type) [Fintype I] [Fintype E] : Prop where
  big : 2000 ≤ q
  rows : Fintype.card I ≤ 8*q^400
  labels : Fintype.card E ≤ 2*q^400

omit [DecidableEq I] [DecidableEq E] [Online.Address I] [Online.Address E] [Online.Numbered E] in
theorem Dimensions.stack (h : Dimensions q I E) (hn : n ≤ 4*q^2) :
    Fintype.card (Slot n I) ≤ q^403 := by
  have hq := h.big
  have hu : Mono q n 4 2 := hn
  have hv : Mono q (Fintype.card I) 8 400 := h.rows
  rw [show Fintype.card (Slot n I) = n * Fintype.card I by simp [Slot]]
  exact (hu.mul hv).shift (by omega)

omit [DecidableEq I] [DecidableEq E] [Online.Address I] [Online.Address E] [Online.Numbered E] in
theorem Dimensions.rows_le (h : Dimensions q I E) : Fintype.card I ≤ q^403 := by
  have hq := h.big
  have hu : Mono q (Fintype.card I) 8 400 := h.rows
  exact (hu.shift (by omega)).trans (Nat.pow_le_pow_right (by omega) (by decide))

omit [DecidableEq I] [DecidableEq E] [Online.Address I] [Online.Address E] [Online.Numbered E] in
theorem Dimensions.labels_le (h : Dimensions q I E) : Fintype.card E ≤ q^403 := by
  have hq := h.big
  have hu : Mono q (Fintype.card E) 2 400 := h.labels
  exact (hu.shift (by omega)).trans (Nat.pow_le_pow_right (by omega) (by decide))

omit [DecidableEq I] [DecidableEq E] [Online.Address I] [Online.Address E] [Online.Numbered E] in
theorem Dimensions.enough (h : Dimensions q I E) (S : Finset E) :
    S.card ≤ (q^56+q^112)*error q := by
  calc
    _ ≤ 2*q^400 := (card_le_univ S).trans h.labels
    _ = q^112 * error q := by unfold error; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

theorem solver (h : Dimensions q I E) (ht : Thin q) (hn : n ≤ 4*q^2) :
    ∃ p : Solver I E n, Sound q p := by
  have hq := h.big
  obtain ⟨m,hm⟩ := ht 403 172 (by decide) (by decide) (Slot n I) E (Fin (q^172))
    (h.stack hn) h.labels_le (by simp)
  refine ⟨fun S => (colour m S (q^56) (q^112) (error q)).ignoreOutput,?_⟩
  intro K _ _ g b A S ha
  have hb : Bounds m g A (q^403) b (q^808) (q^404) := ⟨hm,ha,h.rows_le,
    h.stack hn,h.labels_le,pow_pos (by omega) _,Nat.pow_le_pow_right (by omega) (by decide)⟩
  obtain ⟨T,J,B,hJ,hw⟩ := colour_spec hb (pow_pos (by omega) 56) (h.enough S)
  have hn' : n ≤ q^403 := (Mono.shift (a := 4) hn (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hi : n * Fintype.card I ≤ q^403 := by simpa [Slot] using h.stack hn
  exact ⟨J,B,hJ,hw.ignoreOutput.weaken (colour_bound hq h.labels hn' hi le_rfl) le_rfl⟩

end Rank2.Large.Paint
