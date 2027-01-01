import FastLDMI.Odd.Project

/-!
# Projecting and lifting entire solution lines
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B : Matrix V V K} {R J : Finset V} {z w f t : V → K} {a b c : K}

theorem project (p : LDMI.Pivot A R B) (alt : Alt B) (sub : R ⊆ J)
    (e : Border A J f z a) : Border B (J \ R) (rhs B R f) (drop R z) a := by
  have s : Supp (J \ R) (drop R z) := by
    intro i h
    by_cases g : i ∈ R
    · simp [drop,swapOn,g]
    · simp [drop,swapOn,g,e.supp i (by simpa [g] using h)]
  refine ⟨s,?_,?_⟩
  · intro i h
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    have w : drop R z - a • keep R f = swapOn R z (A *ᵥ z) := by
      ext j
      by_cases g : j ∈ R
      · simp [drop,keep,swapOn,g,eq_neg_of_add_eq_zero_left (e.eq j (sub g))]
      · simp [drop,keep,swapOn,g]
    have b : B *ᵥ (drop R z - a • keep R f) = swapOn R (A *ᵥ z) z := by
      rw [w]; exact p z
    rw [mulVec_sub,mulVec_smul] at b
    have k := congrFun b i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,swapOn,if_neg v] at k
    rw [rhs,Pi.sub_apply]
    linear_combination k + e.eq i u
  · rw [← recover_dot alt _ _ _ s,recover_input p sub e]
    exact e.last

theorem restore (p : LDMI.Pivot A R B) (a₀ : Alt A) (b₀ : Alt B) (sub : R ⊆ J)
    (e : Border B (J \ R) (rhs B R f) w a) :
    Border A J f (recover B R f w a) a := by
  let x := w - a • keep R f
  have v : swapOn R x (B *ᵥ x) = recover B R f w a := by
    ext i
    by_cases h : i ∈ R <;> simp [recover,swapOn,x,keep,h]
  have eq : A *ᵥ recover B R f w a = swapOn R (B *ᵥ x) x := by
    rw [← v]
    exact (p.symm a₀ b₀) x
  refine ⟨?_,?_,?_⟩
  · intro i h
    simp [recover,swapOn,mt (@sub i) h,e.supp i (by simp [h])]
  · intro i h
    rw [eq]
    by_cases g : i ∈ R
    · simp [swapOn,x,g,keep,e.supp i (by simp [g])]
    · rw [swapOn,if_neg g]
      have y := e.eq i (mem_sdiff.mpr ⟨h,g⟩)
      rw [rhs,Pi.sub_apply] at y
      unfold x
      rw [mulVec_sub,mulVec_smul,
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination y
  · rw [recover_dot b₀ _ _ _ e.supp]
    exact e.last

theorem project_line (p : LDMI.Pivot A R B) (a₀ : Alt A) (b₀ : Alt B) (sub : R ⊆ J)
    (e : BorderedLine A J f) : BorderedLine B (J \ R) (rhs B R f) := by
  obtain ⟨z,a,h,n,u⟩ := e
  refine ⟨_,_,project p b₀ sub h,?_,fun w b k => ?_⟩
  · by_contra! q
    have v := recover_input p sub h
    rw [q.1,q.2,recover_zero] at v
    exact n.elim (fun g => g v.symm) (fun g => g q.2)
  · obtain ⟨c,y,t⟩ := u _ _ (restore p a₀ b₀ sub k)
    have g := congrArg (drop R) y
    rw [drop_recover _ _ _ _ k.supp,drop_scale] at g
    exact ⟨c,g,t⟩

theorem recover_nonzero (B : Matrix V V K) (f : V → K)
    (e : Border B (J \ R) (rhs B R f) w a) (n : w ≠ 0 ∨ a ≠ 0) :
    recover B R f w a ≠ 0 ∨ a ≠ 0 := by
  by_contra! q
  have y := drop_recover B f w a e.supp
  rw [q.1] at y
  have z : drop R (0 : V → K) = 0 := by ext; simp [drop,swapOn]
  rw [z] at y
  exact n.elim (fun g => g y.symm) (fun g => g q.2)

end
end FastLDMI.Odd
