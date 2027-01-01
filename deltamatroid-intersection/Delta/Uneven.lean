module

public import Delta.Blocks

/-! Reading the overlaps and charging an uneven product. -/
@[expose] public section

namespace Delta
open Polynomial Finset Matrix View
noncomputable section

variable {W F : Type*} [Field F] {r : Rate} {Γ : View W F} {d n k b D p : ℕ}

/-- With piece degrees at most 2d at most three locations can contribute.
The three indices are predetermined by k and d. -/
def overlaps (n k d : ℕ) := univ.filter fun i : Fin n => i.val ≤ k/d ∧ k/d ≤ i.val+2

theorem overlaps_card (n k d) : (overlaps n k d).card ≤ 3 := by
  have he : (overlaps n k d).card ≤ (range 3).card := by
    apply card_le_card_of_injOn (fun i => k/d-i.val)
    · intro a ha
      have hh := (mem_filter.mp ha).2
      rw [Finset.mem_coe, mem_range]
      change k/d - a.val < 3
      omega
    · intro a ha b hb he
      have h₁ := (mem_filter.mp ha).2
      have h₂ := (mem_filter.mp hb).2
      change k/d - a.val = k/d - b.val at he
      exact Fin.ext (by omega)
  simpa using he

theorem readOverlap {A : Fin n → W → F[X]} (hd : 0 < d) (k : ℕ)
    (ha : ∀ i l, Γ.Has fun w => (A i w).coeff l)
    (hb : ∀ w, Γ.live w → ∀ i, (A i w).natDegree ≤ d+d) :
    Build r Γ 3 fun w => (∑ i : Fin n, X^(i.val*d) * A i w).coeff k := by
  let f := fun (i : Fin n) (w : W) => (X^(i.val*d)*A i w).coeff k
  have hf (i : Fin n) : Build r Γ 0 (f i) := by
    simp only [f,coeff_X_pow_mul']
    by_cases h : i.val*d ≤ k
    · simp only [h, ↓reduceIte]; exact (ha _ _).build
    · simp only [h, ↓reduceIte]; exact Γ.zero.build
  have hc : (overlaps n k d).card * (0+1) ≤ 3 := by
    simpa using overlaps_card n k d
  refine Build.congr ((Build.sum (overlaps n k d) (fun i _ => hf i)).weaken hc) ?_
  intro w hw
  rw [finsetSum_coeff]
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  unfold f
  rw [coeff_X_pow_mul']
  split
  next h =>
    have h₁ := (Nat.le_div_iff_mul_le hd).mpr h
    have h₂ : i.val + 3 ≤ k/d := by
      simp only [overlaps, mem_filter, mem_univ, true_and] at hi
      omega
    have h₃ := (Nat.le_div_iff_mul_le hd).mp h₂
    rw [add_mul] at h₃
    exact coeff_eq_zero_of_natDegree_lt ((hb w hw i).trans_lt (by omega))
  next => rfl

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem Fast.uneven (f : Fast W F r D p)
    {s : J → ℕ} {t : K → ℕ} {A : W → Matrix I J F[X]} {B : W → Matrix J K F[X]}
    (hp : 0 < b) (hl : 2*b ≤ r.limit) (hd : b ≤ D)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b)
    (hs : mass s ≤ D) (ht : mass t ≤ D) (ha : Γ.HasP A) (hb : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) s t) :
    BuildP r Γ (14*p*b*D) fun w => A w * B w := by
  obtain ⟨d,dp,dd,dl,du⟩ := block_size hp hd
  let U := fun w => splitCols s d (A w)
  let V := fun w => splitCols t d (shiftedRows s d (B w))
  have hu (w) : Small (U w) d := split_small _ _ _
  have hv (w) : Small (V w) d := split_small _ _ _
  have hcost : p*(2*b)*(2*b)*d + Fintype.card I*(mass t+Fintype.card K)*3 ≤ 14*p*b*D := by
    have h₁ := Nat.mul_le_mul_left (4*p*b) du
    have h₂ := Nat.mul_le_mul (hi.trans (Nat.le_mul_of_pos_left _ f.pos))
      (Nat.add_le_add ht (hk.trans hd))
    linarith only [h₁,h₂]
  refine Plan.weaken ((f.product (by omega) hl (hi.trans (by omega))
    (pieces_card s hs hj dp dl) (pieces_card t ht hk dp dl) dp dd
    (ha.split s d) ((hb.shifted s d).split t d) (fun w _ => hu w) (fun w _ => hv w)).bind ?_) hcost
  intro Δ e huv
  refine buildBounded (s := t) (fun w hw => (ba w (e.1 w hw)).mul (bb w (e.1 w hw))) ?_
  intro i j k _
  refine (readOverlap (A := fun l w => (U w * V w) i ⟨j,l⟩) dp k
    (fun l a => huv i ⟨j,l⟩ a)
    (fun w _ l => ((hu w).mul (hv w)) _ _)).congr ?_
  intro w hw
  exact congrArg (fun M : Matrix I K F[X] => (M i j).coeff k)
    (linearize (ba w (e.1 w hw)) (bb w (e.1 w hw)) dp)

end
end Delta
