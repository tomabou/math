import NR53.UncutScreen

/-! Two transformations of the very same table. The first supplies the clock between different new groups. The second restores the interior needed at the next scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut

variable {b₁ b₂ : Held.Offset F}

def closing (w : Look R z P) : Fin n → F := fun i => 0 - w.guide.coeff i

theorem coord_map (w : Look R z P) :
    offsetMap w.guide.stage.pin (closing w) = colsMap w.guide.vec := by
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply]
  change offsetMap _ _ (axis F i) = colsMap _ (axis F i)
  rw [offset_axis,colsMap_axis,w.guide.coeff_pin,closing,zero_sub,neg_smul,sub_eq_add_neg]

theorem pull_source (w : Look R z P) :
    (fun i => D.c i + closing w i * D.c (w.guide.stage.pin i)) =
      w.guide.pullRow D.c := by
  funext i
  change _ = D.c ⬝ᵥ w.guide.vec i
  rw [w.guide.coeff_pin,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,closing]
  simp [sub_eq_add_neg]

theorem first_change (w : Look R z P)
    (q : Depicts z.1.1.1.1.1.2 C D.c f)
    (u : Directions z.1.1.1.1.1.2 w.guide.stage.pin (closing w) b₁) :
    Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c)
      (Held.after f b₁ b₁) := by
  have m := u.action q
  rw [coord_map,pull_source] at m
  exact m

theorem second_change (w : Look R z P)
    (q : Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f)
    (u : Directions z.1.1.1.1.1.2 w.guide.stage.pin w.peel.coeff b₂) :
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c (Held.after f b₂ b₂) := by
  have e : w.peel.family.c = (fun i => w.guide.pullRow D.c i +
      w.peel.coeff i * w.guide.pullRow D.c (w.guide.stage.pin i)) :=
    funext fun i => w.peel.ray_at (w.guide.pullRow D.c) i
  rw [e]
  exact u.action q

theorem in_row {v : Drive F} {i j : Fin n}
    (y : Front.paint n v i = Front.paint n v j) (h : j.val < v.1.1.1.2) : i.val < v.1.1.1.2 := by
  by_contra e
  simp [Front.paint,side,small,h,e] at y

theorem closing_inside (w : Look R z P) (i : Fin n)
    (b : closing w i ≠ 0) (h : i.val < z.1.1.1.1.1.2) :
    (w.guide.stage.pin i).val < z.1.1.1.1.1.2 := by
  have c : w.guide.coeff i ≠ 0 := by simpa [closing] using b
  exact in_row (Save.homogeneous w.guide D.form w.state.root.priced w.state.root.one_color i c).2 h

theorem peeling_inside (w : Look R z P) (i : Fin n)
    (b : w.peel.coeff i ≠ 0) (h : i.val < z.1.1.1.1.1.2) :
    (w.guide.stage.pin i).val < z.1.1.1.1.1.2 :=
  in_row (w.peel.shear.same i b).2 h

end Uncut

end NR53.Phys
