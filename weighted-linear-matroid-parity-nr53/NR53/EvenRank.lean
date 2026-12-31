import NR53.Layout

/-! Alternating nonsingular forms have even size, also in
characteristic two. A two-coordinate pivot reduces the size by two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset Classical
variable {F I : Type} [Field F] [Fintype I] {A : Matrix I I F}

theorem Regular.edge (h : Regular A) (i : I) : ∃ j, A i j ≠ 0 := by
  obtain ⟨x,e⟩ := h.surj (axis F i)
  by_contra! v
  have p : A i ⬝ᵥ x = axis F i i := congrFun e _
  rw [show A i = 0 from funext (v ·),zero_dotProduct] at p
  simp [axis] at p

theorem Regular.even {I : Type} [Fintype I] {A : Matrix I I F} (h : Regular A) (a : Alt A) : Even (Fintype.card I) := by
  cases isEmpty_or_nonempty I with
  | inl e => simp
  | inr e =>
    obtain ⟨i⟩ := e
    obtain ⟨j,q⟩ := h.edge i
    let X := {j : I // j ≠ i}
    let k : X := ⟨j,fun m => q (by rw [m,a.diagonal])⟩
    let Y := {l : X // l ≠ k}
    let f : Y → I := fun y => y.1.1
    let b : Option (Option Y) ≃ I :=
      (Equiv.optionCongr (Equiv.optionSubtypeNe k)).trans (Equiv.optionSubtypeNe i)
    have u : Fintype.card I = Fintype.card Y + 1 + 1 := by
      rw [← Fintype.card_congr b,Fintype.card_option,Fintype.card_option]
    have m := (relabel A id (push j i f) b (by rintro (_|_|_) <;> rfl)).mp h
    rw [← a.test_push,pivot_iff (mul_inv_cancel₀ q)] at m
    have v := m.even ((a.pull f).add ((biv_alt _ _).smul _))
    rw [u,add_assoc]
    exact v.add (even_two)
termination_by Fintype.card I
decreasing_by exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) u.symm

theorem Alt.odd_kernel (a : Alt A) (h : Odd (Fintype.card I)) :
    ∃ x, A *ᵥ x = 0 ∧ x ≠ 0 := by
  apply singular_iff.mp
  intro u
  exact (Nat.not_even_iff_odd.mpr h) (u.even a)

theorem Alt.radical (a : Alt A) (h : Even (Fintype.card I)) {f : I → F} (n : f ≠ 0) :
    ∃ x, x ≠ 0 ∧ f ⬝ᵥ x = 0 ∧ ∀ y, f ⬝ᵥ y = 0 → y ⬝ᵥ A *ᵥ x = 0 := by
  have e : Odd (Fintype.card (Option I)) := by
    rw [Fintype.card_option]
    exact h.add_odd odd_one
  obtain ⟨z,p,q⟩ := (a.border f).odd_kernel e
  obtain ⟨b,x,rfl⟩ := split z
  rw [action,cons_eq_zero,sub_eq_zero] at p
  refine ⟨x,?_,p.1,?_⟩
  · intro m
    have d := p.2
    rw [m,mulVec_zero] at d
    rw [(smul_eq_zero.mp d.symm).resolve_right n,m,cons_zero] at q
    contradiction
  · intro y t
    rw [p.2,dotProduct_smul,dotProduct_comm,t,smul_zero]

end NR53.Skew
