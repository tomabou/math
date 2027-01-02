import NR15.Tier.Profile
import NR53.CompressCode

/-! Uniform profile computation in both aspect ratios. In a tall
instance first keep a maximum independent family of rows. -/
set_option autoImplicit false
namespace NR15.Tier.Profile
open NR53 NR53.Elim Finset Matrix
variable {F : Type} [Field F] [DecidableEq F]

def takeRows (n w : ℕ) (X : Grid F) (h : 0 < n) :
    (Fin n → F) →ₗ[F] Fin w → F where
  toFun u i := u ⟨label n (eliminate w n n (flipTable n w X)) i.val, label_lt h _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem take_column (n w : ℕ) (X : Grid F) (h : 0 < n) (j : Fin w) :
    takeRows n w X h ((block n w X).col j) = (block w w (short n w X)).col j := by
  ext i
  simp [takeRows, block, short]

def liftRows (n w : ℕ) (X : Grid F) :=
  (block w n (eliminate w n n (flipTable n w X)).2)ᵀ.mulVecLin

theorem lift_column (n w : ℕ) (X : Grid F) (h : 0 < n) (j : Fin w) :
    liftRows n w X ((block w w (short n w X)).col j) = (block n w X).col j := by
  let Y := flipTable n w X
  let A := eliminate w n n Y
  obtain ⟨s,r⟩ := eliminate_spec (le_refl n) w Y
  ext i
  have a := s.expand r le_rfl i.isLt j.val j.isLt
  change Y j.val i.val = ∑ k : Fin w, Y j.val (label n A k.val) * A.2 k.val i.val at a
  have e (k : Fin w) : Y j.val (label n A k.val) = X (label n A k.val) j.val :=
    rectangle_in _ j.isLt (label_lt h A _)
  have d : Y j.val i.val = X i.val j.val := rectangle_in _ j.isLt i.isLt
  rw [d] at a
  simp_rw [e] at a
  change (block w n A.2)ᵀ i ⬝ᵥ (block w w (short n w X)).col j = X i.val j.val
  rw [a, dotProduct]
  apply sum_congr rfl
  intro k _
  rw [mul_comm]
  simp only [transpose_apply, col_apply, block, of_apply, short, rectangle_in _ k.isLt j.isLt]
  rfl

def profile (n w : ℕ) (X : Grid F) : Table F :=
  if w < n then eliminate w w w (short n w X) else eliminate n w w X

abbrev Output (F : Type) := ℕ × Table F × ℕ × Mem ℕ

def output (n w : ℕ) (X : Grid F) : Output F :=
  let r := min n w
  let A := profile n w X
  (r, A, tally w A.1 r, back r w A.1)

theorem profile_tiers {W : Type} [Preorder W] {w n : ℕ}
    (weight : Fin w → W) (order : Monotone weight) (X : Grid F) :
    Tiers F (block n w X).col weight (pivot (min n w) w (profile n w X)) := by
  let P (r : ℕ) (A : Table F) := Tiers F (block n w X).col weight (pivot r w A)
  change P (min n w) (profile n w X)
  unfold profile
  by_cases lt : w < n
  · rw [ite_eq_left lt, min_eq_right lt.le]
    unfold P
    have small := eliminate_tiers weight order w (short n w X)
    have thin : takeRows n w X (by omega) ∘ (block n w X).col =
        (block w w (short n w X)).col := funext (take_column n w X _)
    have thick : liftRows n w X ∘ (block w w (short n w X)).col = (block n w X).col :=
      funext (lift_column n w X (by omega))
    constructor
    · apply LinearIndependent.of_comp (takeRows n w X (by omega))
      rw [← Function.comp_assoc, thin]
      exact small.independent
    · intro d
      have a := small.map (liftRows n w X) d
      rw [thick] at a
      exact a
  · rw [ite_eq_right lt, min_eq_left (le_of_not_gt lt)]
    exact eliminate_tiers weight order n X

theorem profile_reduced (w n : ℕ) (X : Grid F) :
    Reduced (min n w) w (profile n w X) := by
  unfold profile
  split
  next lt =>
    rw [min_eq_right lt.le]
    exact (eliminate_spec le_rfl _ _).2
  next nlt =>
    rw [min_eq_left (le_of_not_gt nlt)]
    exact (eliminate_spec le_rfl _ _).2

theorem output_count (n w : ℕ) (X : Grid F) :
    (output n w X).2.2.1 = (live (min n w) w (profile n w X)).card :=
  tally_eq _ _ _

theorem output_back (n w : ℕ) (X : Grid F) (j : Fin w) :
    (output n w X).2.2.2 j.val < min n w ↔
      j ∈ Set.range (pivot (min n w) w (profile n w X)) := by
  let A := profile n w X
  constructor
  · intro h
    by_contra hn
    have no (i : ℕ) (hi : i < min n w) : A.1 i ≠ j.val := by
      intro e
      exact hn ⟨⟨⟨i,hi⟩,(live_iff _).mpr (e.symm ▸ j.isLt)⟩, Fin.ext e⟩
    change back (min n w) w A.1 j.val < _ at h
    rw [back_miss _ _ _ _ no] at h
    exact h.false
  · rintro ⟨i,rfl⟩
    exact ((profile_reduced w n X).back_hit i.val.isLt
      ((live_iff _).mp i.property)).trans_lt i.val.isLt

end NR15.Tier.Profile
