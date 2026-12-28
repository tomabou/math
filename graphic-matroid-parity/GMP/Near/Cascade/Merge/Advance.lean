import GMP.Near.Cascade.Merge.Domain

/-!
# Local merge invariant
-/

namespace GMP.Near.Cascade.Merge

variable {s : Streams} {n v h : Sizes} {z : Node}

def Lowest (n v h : Sizes) (a : ℕ) :=
  (v.1 < n.1 → a ≤ h.1) ∧ (v.2.1 < n.2.1 → a ≤ h.2.1) ∧
    (v.2.2 < n.2.2 → a ≤ h.2.2)

theorem selected (fit : Fits n v) (active : total v < total n) (h : Sizes) :
    (winner n v h = 0 ∧ v.1 < n.1 ∧ Lowest n v h h.1) ∨
    (winner n v h = 1 ∧ v.2.1 < n.2.1 ∧ Lowest n v h h.2.1) ∨
    (winner n v h = 2 ∧ v.2.2 < n.2.2 ∧ Lowest n v h h.2.2) := by
  simp only [winner,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Lowest]
  unfold Fits at fit
  unfold total at active
  split_ifs <;> omega

theorem Lowest.upper {a : ℕ} (h : Lowest n v (heads s v) a) (mono : monotone s n) :
    Upper s n v a :=
  ⟨Above.head mono.1 h.1,Above.head mono.2.1 h.2.1,Above.head mono.2.2 h.2.2⟩

theorem Valid.advance (a : Valid s n z) (mono : monotone s n) (active : total z.2 < total n) :
    Transition s n z (next s n z) := by
  have fit := a.fits
  unfold next step
  dsimp only
  rcases selected fit active (heads s z.2) with ⟨eq,lt,first⟩|⟨eq,lt,first⟩|⟨eq,lt,first⟩
  · rw [eq,ite_eq_left rfl]
    have bound := first.upper mono
    have lo := a.upper.1 _ lt le_rfl
    refine ⟨⟨⟨lt,fit.2⟩,⟨a.lower.1.take lo,a.lower.2.1.extend lo,a.lower.2.2.extend lo⟩,
      ⟨bound.1.grow,bound.2⟩⟩,?_,lo,bound⟩
    simp only [total]
    omega
  · simp only [eq,ite_true,show (1:ℕ) ≠ 0 by decide,ite_false]
    have bound := first.upper mono
    have lo := a.upper.2.1 _ lt le_rfl
    refine ⟨⟨⟨fit.1,lt,fit.2.2⟩,⟨a.lower.1.extend lo,a.lower.2.1.take lo,a.lower.2.2.extend lo⟩,
      ⟨bound.1,bound.2.1.grow,bound.2.2⟩⟩,?_,lo,bound⟩
    simp only [total]
    omega
  simp only [eq,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,ite_false]
  have bound := first.upper mono
  have lo := a.upper.2.2 _ lt le_rfl
  refine ⟨⟨⟨fit.1,fit.2.1,lt⟩,⟨a.lower.1.extend lo,a.lower.2.1.extend lo,a.lower.2.2.take lo⟩,
    ⟨bound.1,bound.2.1,bound.2.2.grow⟩⟩,?_,lo,bound⟩
  simp only [total]
  omega

end GMP.Near.Cascade.Merge
