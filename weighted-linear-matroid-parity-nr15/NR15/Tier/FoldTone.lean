import NR15.Tier.FoldPanel
/-! Recover the alternating, opposite-colour portion of a full
uncut table. Its values suffice because every restored column
is supported on its original grade. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
abbrev Square (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

abbrev ink (x : Cabinet F) (i : Fin n) := i.val < Level.count x

def shade (x : Cabinet F) (C : Square F n) : Square F n :=
  Matrix.of fun i j => if ink x i then (if ink x j then 0 else C i j)
    else if ink x j then - C j i else 0

theorem shade_diag (x : Cabinet F) (C : Square F n) (i : Fin n) : shade x C i i = 0 := by
  simp only [shade,Matrix.of_apply]
  split <;> simp_all

theorem shade_neg (x : Cabinet F) (C : Square F n) (i j : Fin n) :
    shade x C i j = -shade x C j i := by
  simp only [shade,Matrix.of_apply]
  split_ifs <;> simp

theorem paint (x : Cabinet F) (i : Fin n) :
    Front.paint n x.1.1 i = if ink x i then 1 else -1 := by
  by_cases h : i.val < x.1.1.1.1.1.2 <;> simp [ink,Front.paint,side,small,Level.count,h]

theorem shadow (a : Alt B) (b : C i j = B i j) (c : C j i = B j i)
    (w : B i j ≠ 0 → Front.paint n x.1.1 i + Front.paint n x.1.1 j = 0) :
    shade x C i j = B i j := by
  simp only [paint] at w
  simp only [shade,Matrix.of_apply]
  split_ifs at w ⊢
  · exact (by_contradiction fun h => by have := w (Ne.symm h); omega)
  · exact b
  · exact (congrArg Neg.neg c).trans (a.entry _ _).symm
  exact (by_contradiction fun h => by have := w (Ne.symm h); omega)

variable (z : Layer R π (Front.paint n x.1.1) h P)

theorem opposite (i : Fin n)
    (a : ¬(ink x (Wedge.home R i) ↔ ink x i)) : z.coeff i = 0 := by
  by_contra t
  have e := (z.shear.same i t).2
  rw [paint,paint] at e
  split_ifs at e <;> omega

theorem record (C : Square F n) (i j : Fin n) :
    Uncut.change C z.L i j = C i j + z.coeff j * C i (Wedge.home R j) +
      z.coeff i * (C (Wedge.home R i) j +
        z.coeff j * C (Wedge.home R i) (Wedge.home R j)) := by
  simp only [Uncut.change,Matrix.of_apply,z.shear.entry,mulVec_add,mulVec_smul,
    add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,axis_dot,
    mulVec, dot_axis,smul_eq_mul]
  ring

theorem sweep (C : Square F n) (i j : Fin n) (e : Wedge.home R j = Wedge.home R i) :
    shade x (Uncut.change C z.L) i j = shade x C i j +
      z.coeff i * shade x C (Wedge.home R i) j - z.coeff j * shade x C (Wedge.home R i) i := by
  have h (v : Fin n) (m : Wedge.home R v = Wedge.home R i)
      (a : ¬(ink x (Wedge.home R i) ↔ ink x v)) : z.coeff v = 0 :=
    opposite z v (by rw [m];exact a)
  simp only [shade,Matrix.of_apply,record z,e]
  by_cases c : ink x i <;> by_cases t : ink x j <;> by_cases s : ink x (Wedge.home R i)
  all_goals
    simp only [c,t,s,ite_true,ite_false]
    try rw [h i rfl (by tauto)]
    try rw [h j e (by tauto)]
    ring

end Wave
end NR15.Tier.Fold
