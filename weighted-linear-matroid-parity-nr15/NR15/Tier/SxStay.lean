import NR15.Tier.SxStand
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {y : I → F}

theorem Range.white (a : Range R color h) (q : Check R color h f)
    (w : districtSpace R v (some r) x) (m : x i ≠ 0) : color i = false := by
  obtain ⟨b,e⟩ := from_some w m
  obtain ⟨k,l,t,u⟩ := a.arrive r (fun s => q.1 (s ▸ b)) b
  rcases t.only _ (e.trans u.symm) with rfl|rfl
  · exact t.fst
  exact t.snd

theorem Range.silent (a : Range R color h) (q : Check R color h f)
    (w : districtSpace R v (some r) x) (m : ¬ localArm R color h i) (e : i ≠ h) :
    (D.B *ᵥ x) i = 0 := by
  apply sum_eq_zero
  intro j _
  dsimp only
  by_cases b : x j = 0
  · rw [b,mul_zero]
  by_cases c : D.B i j = 0
  · rw [c,zero_mul]
  have y := a.white q w b
  have d := a.graded _ _ c
  have t : color i = true := by cases l : color i <;> simp [*] at d ⊢
  obtain ⟨u,l⟩ := from_some w b
  exact (c (a.quiet _ t (fun g => m ⟨g,t,e⟩) _ (by rw [l];exact u))).elim

def shelter (R : Hubs D H) (color : I → Bool) (h : I) (f : I → F) (k : I) :=
  if k = h then 1 else if localArm R color h k then f k else 0

theorem Range.exclude (a : Range R color h) (q : Check R color h f) :
    axis F h ∉ R.W univ D.c := by
  let z := shelter R color h f
  apply fenced q.1 (show z h ≠ 0 by simp [z,shelter])
  · intro r x m y b
    have w : D.B *ᵥ y = (D.B *ᵥ y) h • z := by
      ext i
      rw [Pi.smul_apply,smul_eq_mul,mul_comm]
      by_cases l : i = h
      · simp [z,shelter,l]
      by_cases t : localArm R color h i
      · have u : z i = f i := by simp [z,shelter,l,t]
        rw [u]
        by_cases n : y = 0
        · rw [n,mulVec_zero,Pi.zero_apply,Pi.zero_apply,mul_zero]
        obtain ⟨j,c⟩ := Function.ne_iff.mp n
        have d := (from_some b (show y j ≠ 0 from c)).1
        obtain ⟨k,l,t₁,rfl⟩ := a.arrive r (fun s => q.1 (s ▸ d)) d
        exact t₁.link b (q.2 k l t₁ d) d t
      simp [z,shelter,l,t,a.silent q b t l]
    have z₁ : z ⬝ᵥ x = 0 := by simpa using m.2
    rw [w,dotProduct_smul,dotProduct_comm,z₁,smul_zero]
  intro r x m s y b
  apply sum_eq_zero
  intro i _
  by_cases l : x i = 0
  · rw [l,zero_mul]
  have u : ¬ InCore R h i := fun e => q.1 (by
    obtain ⟨z,d⟩ := from_some m l
    rw [← show R.ofAxis i = R.ofAxis h from e,d]
    exact z)
  rw [a.silent q b (fun e => u e.1) (fun e => u (congrArg _ e)),mul_zero]

theorem Core.stays (u : Core g color h) (n : Range R color h) (z : D.c h = 0)
    (a : g.point h ≠ h → color (g.point h) ≠ color h)
    (t : Twin R i j) (w : D.c i ≠ 0 ∨ D.c j ≠ 0)
    (d : slope D.c (D.B h) i j ≠ 0) :
    g.point h = h ↔ Check R color h (driven D h i j) := by
  constructor
  · intro e
    have v := u.indirect e z t w d
    refine ⟨?_,?_⟩
    · rintro ⟨k,r,m⟩
      exact m (u.quiet e z ((congrArg g.pin r).trans e))
    intro k l p b
    apply (v.joins p).mp
    intro r
    obtain ⟨s,r₁,y⟩ := b
    exact y (u.quiet e z ((congrArg g.pin r₁).trans r))
  intro q
  by_contra b
  have y : g.active h := by rw [Guide.active,ite_eq_left u.live];exact Ne.symm b
  have r := g.member y
  rw [Guide.vec,u.coeffZero (a b),zero_smul,sub_zero] at r
  exact n.exclude q r

end NR15.Petal
