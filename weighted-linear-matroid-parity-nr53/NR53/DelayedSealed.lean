import NR53.DelayedClosed
import NR53.Visibility
import NR53.Grouping

/-! At a visible resolution every true full part has reached wide status; no activation was lost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}
namespace Closed
variable [Fintype H] (s : Closed E M L σ)

/-! Each genuine component is represented by one group. No equality outside the group is needed to obtain the scaled equation. -/
section

include s

theorem blocks_line (k : H) : R.Blocks univ D.c (R.line M k) := by
  rw [s.exact_test]
  apply s.final.restrict
  intro i a h
  rw [← s.eq h]
  exact s.gate a

omit [Fintype H] in
theorem line_pin (a : (M k).live) : R.line M k (M k).pin ≠ 0 := by
  have e : M (R.ofAxis (M k).pin) = M k := s.anchor _
  have q : R.leader M (R.ofAxis (M k).pin) = R.leader M k :=
    congrArg (fun r : Cell F I => R.ofAxis r.pin) e
  simpa [line,slice,q] using s.nonzero a

theorem scale (a : (M k).live) (b : E.full k) :
    ∃ c : F, c ≠ 0 ∧ R.line M k = c • E.row k := by
  obtain ⟨c,u,h⟩ := E.full_signal b
    (fun x p v => (dotProduct_comm ..).trans
      ((R.blocks_iff ..).mp (s.blocks_line k) x (E.in_space b p v)))
    (s.refines k) (s.line_pin a)
  refine ⟨c,u,funext fun i => ?_⟩
  by_cases m : E.together k (R.ofAxis i)
  · exact h i m
  · have q : R.leader M (R.ofAxis i) ≠ R.leader M k :=
      fun e => m (s.same (s.eq e.symm))
    simp [line,slice,q,E.supported _ _ m]

theorem merged_live (a : (M k).live) (b : (M l).live) :
    M k = M l ↔ E.together k l := by
  refine ⟨s.same,fun h => ?_⟩
  by_cases e : E.full k
  · have f := (E.same h).mp e
    obtain ⟨c,u,p⟩ := s.scale a e
    obtain ⟨d,_,q⟩ := s.scale b f
    have n : E.row l (M l).pin ≠ 0 := by
      intro z
      exact s.line_pin b (by rw [q,Pi.smul_apply,z,smul_zero])
    have m : R.line M k (M l).pin ≠ 0 := by
      rw [p,E.agree h,Pi.smul_apply]
      exact mul_ne_zero u n
    have g : R.leader M (R.ofAxis (M l).pin) = R.leader M k := by
      by_contra y
      exact m (by simp [line,slice,y])
    exact (s.eq g.symm).trans (s.anchor l)
  · exact congrArg M (E.singleton h e)

theorem contains (a : (M k).live) (b : E.full k) (u : E.row k i ≠ 0) :
    M (R.ofAxis i) = M k := by
  obtain ⟨c,f,e⟩ := s.scale a b
  have m : R.line M k i ≠ 0 := by rw [e,Pi.smul_apply];exact mul_ne_zero f u
  apply s.eq
  by_contra t
  exact m (by simp [line,slice,t])

theorem narrow_zero (a : (M k).live) (b : ¬(M k).wide) :
    (M k).entry (R.hub k) = 0 := by
  have h : L.used (R.hub k) := s.all _ (by
    simp only [Hubs.permits,R.own,ite_eq_right b]
    exact ⟨a,trivial⟩)
  have e := s.gate h
  rwa [s.narrow _ h (by rwa [R.own]),R.own,dot_axis] at e

end

/-! Use the final saturation facts to turn the delayed result into a static sealed certificate with the identical posted vectors, pins and widths. -/
section

include s

theorem shade_scale (a : (M k).live) (b : E.full k) :
    E.proportional k (shade R M k).entry := by
  obtain ⟨c,u,p⟩ := s.scale a b
  refine ⟨c,u,?_⟩
  intro i e
  by_cases t : (M (R.ofAxis i)).live
  · have h := (s.merged_live t a).mpr (E.eqv.symm e)
    have d : R.leader M (R.ofAxis i) = R.leader M k :=
      congrArg (fun r : Cell F I => R.ofAxis r.pin) h
    rw [Frame.at_entry a h]
    simpa [line,slice,d,h] using congrFun p i
  have g : E.row k i = 0 := by
    by_contra r
    exact t (by rw [s.contains a b r];exact a)
  have q : (M (R.ofAxis i)).time ≠ (M k).time :=
    fun l => t (by rw [Cell.live,l];exact a)
  simp [shade,q,g]

theorem shade_board : Board E (shade R M) := by
  refine ⟨fun k => shade_eq (s.anchor k),s.alone,s.touched,fun _ => s.shade_pin,
    ?_,?_,fun _ _ => s.shade_equal,s.refines,s.bright,s.large,?_⟩
  · intro k c h
    rw [Frame.at_entry (R:=R) (M:=M) (i:=R.hub k) c (by rw [R.own])]
    exact s.narrow_zero c h
  · intro k i h t
    have m : (M (R.ofAxis i)).time ≠ (M k).time := by
      intro e
      rcases t with d|d
      · exact d (by rw [shade_live,Cell.live,e];exact h)
      · exact d.ne e.symm
    exact ite_eq_right (fun q => m q.2)
  · intro k i h a d
    have f : M (R.ofAxis i) = M k := s.contains h a d
    rw [shade_eq f]
    exact ⟨h,le_rfl,s.shade_scale h a⟩

theorem sealed : Sealed E (shade R M) L :=
  ⟨⟨s.shade_board,s.permits,fun _ h _ e => shade_eq (s.inner _ h _ e),
    fun _ => s.shade_gate,s.space,s.basis,s.narrow⟩,
    s.all,fun _ h _ a d => s.between h a (fun e => d (shade_eq e)),s.untouched⟩

end

end Closed
end Delayed

end NR53.Skew.Hubs
