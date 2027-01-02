import NR15.Tier.StudyPositive

/-! Restoring the empty-input coordinate. Its label is the earliest
one with a nonzero scalar part, and has zero vector part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR53.Wedge.Recover NR15.Root.Tags SignedTerminal Chart
variable {F : Type} [Field F] {I J : Type} [Fintype I] [DecidableEq I]
  {v : J → Option I → F} {w : J → I → F} {u : J → F} {o : J} {k : J → ℤ}

theorem add_scalar [DecidableEq F]
    (a : ∀ j, v j = cons (u j) (w j)) (b : u o = 1) (c : w o = 0)
    (p : ∀ j, j ≠ o → u j ≠ 0 → k o < k j) :
    greedy F v k = insert o (greedy F w k) := by
  have zero (j) (h : k j < k o) : u j = 0 :=
    not_ne_iff.mp fun r => h.not_ge (p j (fun e => h.ne (congrArg k e)) r).le
  ext j
  constructor
  · intro g
    by_cases n : j = o
    · exact .inl n
    right
    obtain ⟨z,m,t⟩ := exposed.mp g
    obtain ⟨r,y,rfl⟩ := Skew.split z
    have l (i) (h : i = j ∨ k i < k j) :
        cons r y ⬝ᵥ v i = y ⬝ᵥ w i := by
      rw [a,dot_cons]
      by_cases h₁ : k o < k j
      · have q := t o h₁
        rw [a,b,c,dot_cons,mul_one,dotProduct_zero,add_zero] at q
        rw [q,zero_mul,zero_add]
      have h₂ : i ≠ o := by
        rintro rfl
        exact h.elim (fun e => n e.symm) h₁
      have le : k i ≤ k j := h.elim (fun e => (congrArg k e).le) LT.lt.le
      have z : u i = 0 := not_ne_iff.mp fun m => h₁ ((p i h₂ m).trans_le le)
      rw [z,mul_zero,zero_add]
    apply exposed.mpr
    exact ⟨y,by rwa [l j (Or.inl rfl)] at m,fun i h => (l i (Or.inr h)).symm.trans (t i h)⟩
  rintro (rfl|g)
  · apply exposed.mpr
    refine ⟨axis F none,?_,?_⟩
    · rw [axis_dot,a,cons_head,b]
      exact one_ne_zero
    intro i h
    rw [axis_dot,a,cons_head,zero i h]
  have y : lookup F some ∘ v = w := by
    funext i
    rw [Function.comp_apply,a]
    rfl
  have m := greedy_map_subset (lookup F some) v k
  rw [y] at m
  exact m g

end NR15.Tier.Study
