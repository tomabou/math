import NR53.FoldShear

/-! The four scalar shears needed on a two-axis component. Every denominator used in the selected branch is nonzero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Fold
variable {F : Type} [Field F]

abbrev Four (F : Type) := (F × F) × (F × F)

def eye (F : Type) [Field F] : Four F := ((1,0),(0,1))
def detTwo (m : Four F) := m.1.1*m.2.2-m.1.2*m.2.1
def upper (x : F) (m : Four F) : Four F :=
  ((m.1.1 + x*m.2.1,m.1.2 + x*m.2.2),m.2)
def lower (x : F) (m : Four F) : Four F :=
  (m.1,(m.2.1 + x*m.1.1,m.2.2 + x*m.1.2))

theorem det_upper (x : F) (m : Four F) : detTwo (upper x m) = detTwo m := by
  unfold detTwo upper
  dsimp
  ring

theorem det_lower (x : F) (m : Four F) : detTwo (lower x m) = detTwo m := by
  unfold detTwo lower
  dsimp
  ring

def factors [DecidableEq F] (m : Four F) : Four F :=
  if m.1.1 = 0 then ((0,m.2.1),(m.1.2,(m.2.2-1)/m.1.2))
  else (((m.1.2-(m.1.1-1))/m.1.1,1),(m.1.1-1,(m.2.1-1)/m.1.1))

def composeFour (t : Four F) : Four F :=
  lower t.2.2 (upper t.2.1 (lower t.1.2 (upper t.1.1 (eye F))))

theorem last_entry {m n : Four F} (g : detTwo m = 1) (f : detTwo n = 1)
    (a : m.1.1 = n.1.1) (b : m.1.2 = n.1.2) (c : m.2.1 = n.2.1) (x : n.1.1 ≠ 0) :
    m = n := by
  have e : m.2.2 = n.2.2 := by
    unfold detTwo at f g
    rw [a,b,c] at g
    exact mul_left_cancel₀ x (sub_left_inj.mp (g.trans f.symm))
  exact Prod.ext (Prod.ext a b) (Prod.ext c e)

theorem factors_ok [DecidableEq F] (m : Four F) (d : detTwo m = 1) :
    composeFour (factors m) = m := by
  rcases m with ⟨⟨a,b⟩,⟨c,z⟩⟩
  change a*z-b*c = 1 at d
  by_cases h : a = 0
  · subst a
    have g : b*c = -1 := by linear_combination -d
    have u : b ≠ 0 := fun w => by simp [w] at g
    simp only [factors,↓reduceIte,composeFour,upper,lower,eye,mul_zero,mul_one,zero_add,add_zero,g,add_neg_cancel,div_mul_cancel₀ _ u,
      Prod.mk.injEq]
    simp
  refine last_entry (n:=((a,b),(c,z))) ?_ d ?_ ?_ ?_ h
  · simp only [composeFour,det_lower,det_upper];simp [detTwo,eye]
  all_goals
    simp only [factors,ite_eq_right h,composeFour,upper,lower,eye]
    field_simp
    ring
end NR53.Wedge.Spin.Fold
