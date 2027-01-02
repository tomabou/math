import NR15.Tier.SelectCode
import NR53.Priority

/-!
Rank profiles without explicit sorting. NR53's priced reduction chooses
pivots of largest integer priority. Its output is valid simultaneously
at every threshold.
-/
set_option autoImplicit false
namespace NR15.Tier.Profile
open NR53 NR53.Elim Finset
variable {F : Type} [Field F] {n w t : ℕ} {X : Grid F} {A : Table F}

theorem priced_tiers {W : Type} [Preorder W] (v : Mem ℤ) (weight : Fin w → W)
    (order : ∀ i j : Fin w, v i.val ≤ v j.val → weight i ≤ weight j)
    (h : Same n t X A.2) (a : Reduced n w A) (hw : w ≤ t) (b : Priced.Ranked v n w A) :
    Tiers F (block n w X).col weight (pivot n w A) := by
  refine ⟨h.independent a hw, fun d => le_antisymm (above_comp_le _ _ _ _ _) ?_⟩
  apply above_le
  intro j hj
  let z := fun k : Fin n => fun i : Fin n => X i.val (label w A k.val)
  have e : (block n w X).col j = ∑ k : Fin n, A.2 k.val j.val • z k := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,block,Matrix.of_apply]
    exact (h.expand a hw j.isLt i.val i.isLt).trans
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  rw [e]
  apply Submodule.sum_mem
  intro k _
  by_cases u : A.1 k.val < w
  · by_cases p : v (A.1 k.val) < v j.val
    · rw [b _ k.isLt _ j.isLt p, zero_smul]
      exact Submodule.zero_mem _
    let y : ↥(live n w A) := ⟨k,(live_iff _).mpr u⟩
    have ge : v j.val ≤ v (pivot n w A y).val := le_of_not_gt p
    have q : z k = (block n w X).col (pivot n w A y) := by
      ext i
      simp [z, label, u, block, pivot, y]
    rw [q]
    apply Submodule.smul_mem
    exact mem_above (w := weight ∘ pivot n w A) (y := y) F
      ((block n w X).col ∘ pivot n w A) (hj.trans (order j _ ge))
  · rw [a.inactive _ k.isLt ((a.limit _ k.isLt).antisymm (Nat.le_of_not_lt u))
        _ j.isLt, zero_smul]
    exact Submodule.zero_mem _

variable [DecidableEq F]

def weighted (n w : ℕ) (X : Grid F) (v : Mem ℤ) : Table F :=
  Priced.eliminate v (min n w) w w (if w < n then short n w X else X)

def indexed (n w : ℕ) (X : Grid F) (v : Mem ℤ) : Output F :=
  let r := min n w
  let A := weighted n w X v
  (r,A,tally w A.1 r,back r w A.1)

theorem weighted_tiers {W : Type} [Preorder W] (v : Mem ℤ)
    (weight : Fin w → W)
    (order : ∀ i j : Fin w, v i.val ≤ v j.val → weight i ≤ weight j)
    (n : ℕ) (X : Grid F) :
    Tiers F (block n w X).col weight (pivot (min n w) w (weighted n w X v)) := by
  let P (r : ℕ) (A : Table F) := Tiers F (block n w X).col weight (pivot r w A)
  change P (min n w) (weighted n w X v)
  by_cases lt : w < n
  · rw [weighted, ite_eq_left lt, min_eq_right lt.le]
    unfold P
    obtain ⟨a,b,c⟩ := Priced.eliminate_spec v (le_refl w) w (short n w X)
    have small := priced_tiers v weight order a b le_rfl c
    have thin : takeRows n w X (by omega) ∘ (block n w X).col =
        (block w w (short n w X)).col := funext (take_column n w X _)
    have thick : liftRows n w X ∘ (block w w (short n w X)).col = (block n w X).col :=
      funext (lift_column n w X (by omega))
    constructor
    · apply LinearIndependent.of_comp (takeRows n w X (by omega))
      rw [← Function.comp_assoc, thin]
      exact small.independent
    · intro d
      have m := small.map (liftRows n w X) d
      rw [thick] at m
      exact m
  · rw [weighted, ite_eq_right lt, min_eq_left (le_of_not_gt lt)]
    obtain ⟨a,b,c⟩ := Priced.eliminate_spec v (le_refl w) n X
    exact priced_tiers v weight order a b le_rfl c

theorem weighted_count (n w : ℕ) (X : Grid F) (v : Mem ℤ) :
    (indexed n w X v).2.2.1 = (live (min n w) w (weighted n w X v)).card :=
  tally_eq _ _ _

theorem weighted_back (n w : ℕ) (X : Grid F) (v : Mem ℤ) (j : Fin w) :
    (indexed n w X v).2.2.2 j.val < min n w ↔
      j ∈ Set.range (pivot (min n w) w (weighted n w X v)) := by
  let A := weighted n w X v
  have r : Reduced (min n w) w A := (Priced.eliminate_spec v le_rfl _ _).2.1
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
    exact (r.back_hit i.val.isLt ((live_iff _).mp i.property)).trans_lt i.val.isLt

end NR15.Tier.Profile
