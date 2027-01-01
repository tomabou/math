import FastLDMI.Audit.LiveTables.Budget

/-! A full family on the same tables. The additional joint constant is used only to include both Schur outputs. -/

namespace FastLDMI.Audit.LiveTables
open MM MM.Schur Coefficients
open MatrixLoops (loads lookup select)
noncomputable section

variable {s : Seed} {g : Kernels} {ε x y z t C S T B : ℝ}

theorem Core.checked (h : Core g ε B C) (e : 0 < ε) (a : 0 < S) (b : 0 < T)
    (w : Rectangular g.wide 1 1 1 (9/4+ε) S)
    (v : Rectangular g.thin 1 1 (1/2) (2+ε) T) :
    LiveMM.Checked g ε S T (joint B S ε) C := by
  have bound : B ≤ joint B S ε := le_joint a
  refine ⟨⟨h.positive.1.trans_le bound,h.positive.2⟩,
    w.accurate a,v.accurate b,h.product,?_,?_,?_,?_⟩
  · intro F _ z test m n X
    letI := test.equality
    obtain ⟨q,r,l,u⟩ := h.inverse F test X
    exact ⟨q,r,l,u.trans (mul_le_mul_of_nonneg_right bound (by positivity))⟩
  · intro F _ z test m n X
    letI := test.equality
    dsimp only
    rw [LiveMM.eliminate_exact (z := z) test]
    exact ⟨rfl,eliminate_valid w.good X,MatrixLoops.eliminate_paid w.good X,
      (Nat.cast_le.mpr (eliminate_le w.good X)).trans (h.budget_bound e a w F test m n)⟩
  · intro F _ z test m D X
    letI := test.equality
    dsimp only
    rw [LiveMM.principal_exact (z := z) test]
    exact ⟨rfl,principal_valid w.good D X,MatrixLoops.principal_paid w.good D X,
      (Nat.cast_le.mpr (principal_le w.good D X)).trans (h.budget_bound e a w F test m m)⟩
  · intro F _ z test m D X
    letI := test.equality
    obtain ⟨q,r,l,u⟩ := h.compact F test D X
    refine ⟨q,r,l,u.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · unfold factor
      exact add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right bound (by positivity))) le_rfl) le_rfl
    · exact le_min (by unfold first; positivity) (by unfold second; positivity)

def Family (g : Kernels) : Prop :=
  ∃ ε S T B C : ℝ, 0 < ε ∧ 0 < S ∧ 0 < T ∧
    Rectangular g.wide 1 1 1 (9/4+ε) S ∧
    Rectangular g.thin 1 1 (1/2) (2+ε) T ∧
    Core g ε B C ∧ LiveMM.Checked g ε S T (joint B S ε) C

theorem family (h : CheckedTables.Family g) : Family g := by
  obtain ⟨ε,S,T,B,C,e,a,b,u,v,f⟩ := h
  have w := rectangular u
  have t := rectangular v
  have k := core f
  exact ⟨ε,S,T,B,C,e,a,b,w,t,k,k.checked e a b w t⟩

end
end FastLDMI.Audit.LiveTables
