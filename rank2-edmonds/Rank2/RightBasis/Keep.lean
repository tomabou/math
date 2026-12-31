import Rank2.RightBasis.Filter

/-! Numerical scan of the row flags returned by elimination. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {m k : ℕ} {u v : Book m} {t : Support u.count}

def retain (u : Book m) (t : Support u.count) (j : Fin u.count) (v : Book m) : Run (Book m) :=
  (Run.step (t j) 8).bind fun b =>
    if b then extend v (u.pick j.rev) else .pure v

def retainCost (k : ℕ) := 14+k*7

theorem retain_ok (hu : StrictMono u.pick) {j : Fin u.count}
    (hv : Filtered u t j.val v) :
    ∃ y, Meets (retain u t j v) y (retainCost u.count) 0 ∧ Filtered u t (j.val+1) y := by
  by_cases h : t j = true
  · refine ⟨_,?_,hv.taken h hu⟩
    have hb : Meets (Run.step (t j) 8) true 8 0 := ⟨h,le_rfl,le_rfl⟩
    unfold retain
    exact (hb.bind (extend_ok _ _)).weaken (by unfold retainCost;have := hv.size;omega) le_rfl
  · refine ⟨v,?_,hv.skipped h⟩
    have hb : Meets (Run.step (t j) 8) false 8 0 :=
      ⟨Bool.eq_false_iff.mpr h,le_rfl,le_rfl⟩
    have he : Meets (Run.pure v) v 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    unfold retain
    exact (hb.bind he).weaken (by unfold retainCost;omega) le_rfl

def filterRows (u : Book m) (t : Support u.count) :
    (k : ℕ) → k ≤ u.count → Run (Book m)
  | 0, _ => .step (Book.empty m) 3
  | k+1, hk =>
    (filterRows u t k (Nat.le_of_succ_le hk)).bind (retain u t ⟨k,hk⟩)

theorem filterRows_ok (hu : StrictMono u.pick) (t : Support u.count) (k : ℕ) (hk : k ≤ u.count) :
    ∃ y, Meets (filterRows u t k hk) y (3+k*retainCost u.count) 0 ∧ Filtered u t k y := by
  induction k with
  | zero =>
    exact ⟨_,⟨rfl,by rw [Nat.zero_mul];exact le_rfl,le_rfl⟩,Filtered.empty _ _⟩
  | succ k ih =>
    obtain ⟨v,hv,hf⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨y,hy,hz⟩ := retain_ok (j := ⟨k,hk⟩) hu hf
    refine ⟨y,?_,hz⟩
    rw [filterRows]
    exact (hv.bind hy).weaken (by rw [Nat.succ_mul];omega) le_rfl

end Rank2.RightBasis
