import NR15.Tier.SxFence
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}


def Check (R : Hubs D H) (color : I → Bool) (h : I) (f : I → F) :=
  ¬ Carrier R (R.ofAxis h) ∧
  ∀ i j, Outer R color h i j → Carrier R (R.ofAxis i) → Free R color h f i j

structure Range (R : Hubs D H) (color : I → Bool) (h : I) : Prop where
  graded : Graded D.B color Bool.not
  arrive : ∀ r, r ≠ R.ofAxis h → Carrier R r →
    ∃ i j, Outer R color h i j ∧ R.ofAxis i = r
  quiet : ∀ k, color k = true → ¬ InCore R h k →
    ∀ i, Carrier R (R.ofAxis i) → D.B k i = 0

theorem Outer.lit (u : Outer R color h i j) (a : Carrier R (R.ofAxis i)) :
    D.c i ≠ 0 ∨ D.c j ≠ 0 := by
  obtain ⟨l,m,w⟩ := a
  rcases u.only _ m with rfl|rfl
  · exact .inl w
  exact .inr w

theorem Outer.source (u : Outer R color h i j) (q : Free R color h f i j)
    (w : Carrier R (R.ofAxis i)) (t : localArm R color h k) :
    slope D.c (D.B *ᵥ action h f k) i j = 0 := by
  obtain ⟨a,b,s,r⟩ := q
  exact (slope_zero _ _ (u.lit w) s r.1).mpr (r.2 k t)

theorem Outer.sum (u : Outer R color h i j) (w : districtSpace R v (some (R.ofAxis i)) x) (y : I → F) :
    y ⬝ᵥ x = x i * y i + x j * y j := by
  have eq : x = x i • axis F i + x j • axis F j := by
    ext l
    by_cases b : l = i
    · rw [b];simp [axis,u.diff]
    by_cases c : l = j
    · rw [c];simp [axis,u.diff.symm]
    have m : x l = 0 := by
      by_contra d
      exact (u.only _ (from_some w d).2).elim b c
    simp [m,axis,b,c]
  conv => lhs; rw [eq,dotProduct_add,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis]
  rfl

theorem Outer.link (u : Outer R color h i j) (w : districtSpace R v (some (R.ofAxis i)) x)
    (q : Free R color h f i j) (z : Carrier R (R.ofAxis i))
    (t : localArm R color h k) :
    (D.B *ᵥ x) k = f k * (D.B *ᵥ x) h := by
  have s : (D.B *ᵥ action h f k) ⬝ᵥ x = 0 := by
    have m := district_source _ w
    rw [u.sum w] at m ⊢
    by_cases e : x i ≠ 0 ∨ x j ≠ 0
    · exact (slope_zero _ _ (u.lit z) e m).mp (u.source q z t)
    push Not at e
    rw [e.1,e.2,zero_mul,zero_mul,add_zero]
  have y := D.form.skew (action h f k) x
  rw [dotProduct_comm x,s,neg_zero,action,sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,
    smul_eq_mul,sub_eq_zero] at y
  exact y

end NR15.Petal
