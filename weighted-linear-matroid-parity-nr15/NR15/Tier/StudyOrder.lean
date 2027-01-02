import NR15.Tier.StudyPrice
import NR15.Tier.StudyFiltered

/-! Transfer of the signed additive order, including the separation
of double sums after dropping the private pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 Finset Classical Incidence
open NR15.Flag.Ordered (Higher)

namespace Radix
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ} {w : I → ℤ} {A B : Finset I}

theorem wins (m : Higher k A B) : bonus k A < bonus k B := by
  obtain ⟨j,b,y⟩ := m
  rw [eq_code,eq_code]
  obtain ⟨r,d⟩ := mem_sdiff.mp b
  refine better (fun i => ?_) (j:=j) ?_ (fun i n => y i ?_)
  · by_cases z : i ∈ A <;> simp [sumBits,bits,z]
  · simp [sumBits,bits,r,d]
  by_cases u : i ∈ A <;> by_cases v : i ∈ B <;> simp [sumBits,bits,u,v] at n ⊢

theorem earlier (v : Function.Injective k) :
    key k w A < key k w B ↔
      (∑ i ∈ A,w i) < (∑ i ∈ B,w i) ∨
      ((∑ i ∈ A,w i) = (∑ i ∈ B,w i) ∧ Higher k B A) := by
  constructor
  · intro h
    have d := left (add_le_add h.le h.le)
    have e : (∑ i ∈ A,w i) ≤ (∑ i ∈ B,w i) := by omega
    rcases e.eq_or_lt with u|u
    · right; refine ⟨u,?_⟩
      rcases Higher.trichotomy v B A with m|m|m
      · exact m
      · exact (h.ne (congrArg _ m.symm)).elim
      have t := wins m
      unfold key at h
      rw [u] at h
      omega
    exact .inl u
  rintro (h|⟨h,u⟩)
  · by_contra! n
    have e := left (add_le_add n n)
    omega
  have t := wins u
  unfold key
  rw [h]
  omega

end Radix

variable {p h : ℕ}

theorem add_label (i : Fin p) (J : Selection p) (h : ℕ) :
    unextended h (insert i J) = insert (Fin.castAdd h i) (unextended h J) := by
  ext k
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m:=p) (n:=h)).surjective k
  cases z with
  | inl j =>
    change Fin.castAdd h j ∈ _ ↔ Fin.castAdd h j ∈ _
    simp [unextended]
  | inr j =>
    change Fin.natAdd p j ∈ _ ↔ Fin.natAdd p j ∈ _
    simp [unextended,Ne.symm (near_ne_far i j)]

theorem restrict_order {key : Selection (p+h) → ℤ} (m : Exterior.Price key) :
    Exterior.Price (key ∘ unextended (p:=p) h) := by
  refine ⟨m.strict.comp (inject_label h p),?_,?_⟩
  · intro x y z w e i
    have u := m.ties _ _ _ _ e (Fin.castAdd h i)
    simpa [bits,unextended] using u
  intro i x y n v
  simp only [Function.comp_apply,add_label]
  exact m.add (Fin.castAdd h i) _ _ (by simpa [unextended]) (by simpa [unextended])

end NR15.Tier.Study
