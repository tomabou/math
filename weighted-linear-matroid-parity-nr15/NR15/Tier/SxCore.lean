import NR15.Tier.SxSolo
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

def action (h : I) (f : I → F) (i : I) := axis F i - f i • axis F h
def InCore (R : Hubs D H) (h i : I) := R.ofAxis i = R.ofAxis h
def localArm (R : Hubs D H) (color : I → Bool) (h i : I) :=
  InCore R h i ∧ color i = true ∧ i ≠ h

def Quiet (R : Hubs D H) (color : I → Bool) (h : I) (f : I → F)
    (i j : I) (a b : F) :=
  a * D.c i + b * D.c j = 0 ∧
  ∀ k, localArm R color h k →
    a * (D.B *ᵥ action h f k) i + b * (D.B *ᵥ action h f k) j = 0

structure Core (g : Guide E) (color : I → Bool) (h : I) : Prop where
  old : R.hub (R.ofAxis h) = h
  live : E.full (R.ofAxis h)
  painted : Graded D.B color Bool.not
  mono : ∃ d, MonoRow color d D.c
  black : ∀ i, color i = true → ¬E.dark (R.ofAxis i) → InCore R h i
  solo : ∀ i, g.point i ≠ g.point h → Solo g i
  visible : E.Visible
  prefer : Prefer g

structure Held (g : Guide E) (color : I → Bool) (h : I) (f : I → F) : Prop
    extends Core g color h where
  pin : g.point h = h
  values : ∀ i, g.point i = h → g.coeff i = f i

theorem Core.parallel (u : Core g color h) (i) :
    MonoRow color (color i) (g.vec i) := by
  obtain ⟨d,a⟩ := u.mono
  exact g.parallel u.painted Bool.not_not a i

theorem Core.white (u : Core g color h) (x : color i = false) (w : color j = false) :
    (D.B *ᵥ g.vec j) i = 0 := by
  apply sum_eq_zero
  intro k _
  dsimp only
  by_cases m : g.vec j k = 0
  · rw [m,mul_zero]
  by_cases y : D.B i k = 0
  · rw [y,zero_mul]
  have q := u.parallel _ _ m
  rw [w,u.painted _ _ y,x] at q
  contradiction

theorem Held.arm (u : Held g color h f) (a : InCore R h i) :
    g.point i = h ∧ g.vec i = action h f i ∧ (g.active i ↔ i ≠ h) := by
  have e : R.ofAxis i = R.ofAxis h := a
  have p : g.point i = h := (congrArg g.pin e).trans u.pin
  exact ⟨p,by rw [Guide.vec,p,u.values i p];rfl,by
    rw [Guide.active,ite_eq_left (by rw [e];exact u.live),p]⟩

theorem Held.quiet (u : Held g color h f) (x : color i = false) (w : color j = false) :
    Quiet R color h f i j a b ↔ Hush g i j a b := by
  constructor
  · rintro ⟨v,q⟩
    refine ⟨v,?_⟩
    intro k t
    by_cases z : color k = true
    · have p := u.black _ z (fun y => g.still y t)
      obtain ⟨_,p₁,p₂⟩ := u.arm p
      rw [p₁]
      exact q _ ⟨p,z,p₂.mp t⟩
    have z₁ : color k = false := Bool.eq_false_iff.mpr z
    rw [u.white x z₁,u.white w z₁,mul_zero,mul_zero,add_zero]
  rintro ⟨v,q⟩
  refine ⟨v,?_⟩
  rintro k ⟨p,_,z⟩
  obtain ⟨_,p₁,p₂⟩ := u.arm p
  rw [← p₁]
  exact q _ (p₂.mpr z)

end NR15.Petal
