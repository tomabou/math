import NR15.Tier.SxStay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}


theorem Core.choice (u : Core g color h) (n : Range R color h)
    (y : InCore R h k) (o : k ≠ h) (e : g.point h = h) :
    D.c h ≠ 0 ∨ (D.c h = 0 ∧ color h = true ∧
      ∃ i j, Outer R color h i j ∧ (D.c i ≠ 0 ∨ D.c j ≠ 0) ∧
      slope D.c (D.B h) i j ≠ 0) := by
  by_cases z : D.c h = 0
  · refine .inr ⟨z,?_,?_⟩
    · cases b : color h
      · exact (u.bright e b y o z).elim
      rfl
    obtain ⟨l,a,b,c,d⟩ := u.path e y o z
    have m : R.ofAxis l ≠ R.ofAxis h := fun p => b ((congrArg g.pin p).trans e)
    obtain ⟨i,j,t,r⟩ := n.arrive _ m d
    rw [← r] at d
    have w := t.lit d
    exact ⟨i,j,t,w,fun x => c ((u.det t.toTwin a (by rw [e];exact b) r.symm w _).mp x)⟩
  exact .inl z

theorem Held.slope (u : Held g color h f)
    (t : Outer R color h i j) (m : g.point i ≠ h)
    (a : E.full (R.ofAxis i)) (y : Quiet R color h f i j (-b) 1) :
    g.point i = i ∧ g.coeff j = b := by
  have e := u.solo i (by rw [u.pin];exact m)
  have z := t.old_pin u.visible u.prefer e a
  have p : g.point j = i := (congrArg g.pin t.right).trans z
  have r := t.hush ((u.quiet t.fst t.snd).mp y) (k:=j)
    (by rw [Guide.active,t.right,ite_eq_left a,p];exact t.diff.symm)
  have l : g.vec j i = -g.coeff j := by simp [Guide.vec,p,axis,t.diff]
  rw [g.lead,l,mul_one,one_mul,sub_eq_zero,neg_inj] at r
  exact ⟨z,r.symm⟩

end NR15.Petal
