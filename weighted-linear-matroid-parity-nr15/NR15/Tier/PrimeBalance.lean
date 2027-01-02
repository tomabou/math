import NR15.Tier.PrimeCell
/-! On the all-singleton basis a physical chart displays the
actual normalized matrix without a further row transformation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Prime
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

theorem unit_chart (A : Mat F r p)
    (e : LocalAxes (∅ : Selection p) (univ : Selection r) ≃ Fin r)
    (i : ↥(univ : Selection r)) (j : Fin p × Bool) :
    chart A e (e (.inr i)) j = A i.val j := by
  have m : base A e * chart A e = A := by
    rw [chart,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (base_unit (completed_empty A) e)),
      Matrix.one_mul]
  have a (l : Fin r) : base A e i.val l = if l = e (.inr i) then 1 else 0 := by
    obtain ⟨s,rfl⟩ := e.surjective l
    rcases s with ⟨j,b⟩|k
    · exact (notMem_empty _ j.property).elim
    by_cases t : k = i
    · subst k; simp [Ordinary.base,Ordinary.old,ids,ground,Pi.basisFun_apply]
    have z := mt Subtype.ext t
    simp [Ordinary.base,Ordinary.old,ids,ground,Pi.basisFun_apply,t,Ne.symm z]
  have v := congrArg (fun Z => Z i.val j) m
  simp only [Matrix.mul_apply,a,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at v
  exact v

theorem unit_balance (a : Layout p (univ : Selection r) n)
    (D : Matrix (Fin n) (Fin n) F)
    (u : ∀ i j, D (a.unit i) (a.unit j) = 0)
    (v : ∀ i j, D (a.unit i) (a.leg j) = A i.val j) :
    Chart.Balance A ∅ a D := by
  intro z g
  have w (i : ↥(univ : Selection r)) :
      (D *ᵥ z) (a.unit i) = (A *ᵥ (z ∘ a.leg)) i.val := by
    change ∑ j, D (a.unit i) j * z j = ∑ j, A i.val j * z (a.leg j)
    rw [← sum_subset (subset_univ (univ.image a.leg)) ?_,sum_image a.pair.injOn]
    · exact sum_congr rfl (fun j _ => by rw [v])
    intro j _ q
    by_cases m : ∃ k, j = a.unit k
    · obtain ⟨k,rfl⟩ := m
      rw [u,zero_mul]
    rw [g j (fun k e => q (mem_image.mpr ⟨k,mem_univ _,e.symm⟩))
      (not_exists.mp m),mul_zero]
  have c : Chart.coeff ∅ (z ∘ a.leg) ((D *ᵥ z) ∘ a.leg) = -(z ∘ a.leg) := by
    funext i; simp [Chart.coeff]
  rw [c,mulVec_neg]
  funext i
  rw [Pi.add_apply,Pi.neg_apply,Chart.units,dite_eq_left (mem_univ _),
    w ⟨i,mem_univ _⟩,neg_add_cancel]
  rfl

variable {N : Family F (Fin n) (Name p S)} {R : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n} {f : Fin n → Prop}

theorem base_balance (q : Ordinary.Physical A e R place f) (v : J = ∅)
    (u : S = univ) (w : Fin p → ℤ) (L : Prices r h) :
    Chart.Balance A J (layout (original q w L)) N.B := by
  subst J S
  apply unit_balance
  · intro i j
    exact q.rows (.inr i) (.inr j)
  intro i j
  exact (q.rect (.inr i) j.1 (notMem_empty _) j.2).trans (unit_chart _ _ i j)

end NR15.Digit.Prime
