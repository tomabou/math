import NR15.Tier.Shift

/-! The translated certificate remains compact. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Shift
open NR53 Finset Matrix Neat
variable {F : Type} [Field F] {r h p e : ℕ}
  {A : Mat F (r+h+h) (p+h)} {Y : Mat F r p}
  {w : Fin p → ℤ} {B : Selection p} {D : Prices (r+h+h) e}

theorem weak (s : ℕ) (g : NR53.Compact Y w B A D) :
    Weak A (Extra.pay h (fun i => 2*fees s w i)) (prices s D) := by
  refine ⟨?_,?_⟩
  · intro i t
    apply g.weak.odd i
    intro n
    exact t (by rw [prices];simp [n])
  intro i x y nz
  rw [minor g.neat _ _ _ _ nz,dist]
  simp only [prices]
  have u := g.weak.localBound i x y nz
  linarith only [mul_le_mul_of_nonneg_left u (Int.natCast_nonneg s)]

theorem clear {s : ℕ} (pos : 0 < s) (g : NR53.Compact Y w B A D) :
    (prices s D).face (required A) = 0 := by
  ext x y
  rw [Prices.face,of_apply,Matrix.zero_apply]
  split
  next v =>
    by_cases u : required A x y = 0
    · exact u
    have both : x ∉ tailSet (r+h) h ∧ y ∈ tailSet (r+h) h := g.neat.bipartite _ _ u
    have dx : delta (r+h) x.val = -4 := by
      induction x using Fin.addCases with
      | left k => exact ite_eq_left k.isLt
      | right k => exact (both.1 (tail_mem _ _)).elim
    have dy : delta (r+h) y.val = 4 := by
      obtain ⟨k,eq⟩ := tail_iff.mp both.2
      rw [← eq]
      exact ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..))
    simp only [prices,dx,dy] at v
    have eq : D.price x + D.price y = 0 := by
      apply (mul_eq_zero.mp (show (s:ℤ) * (D.price x + D.price y) = 0 by linarith)).resolve_left
      exact_mod_cast pos.ne'
    have k := congrArg (fun M => M x y) g.clear
    simpa [Prices.face,eq] using k
  rfl

theorem live {s : ℕ} (pos : 0 < s) (D : Prices (r+h+h) e) :
    (prices s D).live = D.live := by
  ext i
  rw [Prices.mem_live,Prices.mem_live,prices]
  simp [Nat.mul_pos_iff_of_pos_left pos]

theorem compact {s : ℕ} (pos : 0 < s) (g : NR53.Compact Y w B A D) :
    NR53.Compact Y (fees s w) B A (prices s D) := by
  refine ⟨⟨g.basis,g.extension,g.neat,weak s g,?_,g.nest,?_⟩,?_,clear pos g⟩
  · rw [value,g.attained,← g.basis.2]
    simp [cost,fees,sum_sub_distrib,← mul_sum]
    ring
  · intro x _ y _
    rw [dist]
    have d (i) : Even (delta (r+h) i) := by
      unfold delta
      split <;> decide
    have e := (g.coherent x (mem_univ _) y (mem_univ _)).mul_left (s:ℤ)
    have u := (e.add (d x.val)).add (d y.val)
    convert u using 1
    simp only [prices]
    ring
  · intro i a j b
    rw [live pos] at a b
    exact g.simple i a j b

end NR15.Tier.Shift
