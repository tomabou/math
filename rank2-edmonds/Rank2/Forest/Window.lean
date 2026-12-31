import Rank2.Forest.Component

/-!
# Keeping only the strips needed on a coordinate set
The row strip also contains the requested right terminal. Thus one
left and one right product suffice even when the column type includes
more than one previously saved input.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit.Palette
open Internal Bundle Transfer Pencil

variable {m s t : ℕ} {J T K : Type} [Field K] (P : Palette m J T K)
    (σ : Fin s → Fin m) (S : Mid s K)

abbrev East (m : ℕ) (J : Type) := Line m ⊕ J

def sheet : Matrix (Line m) (East m J) K :=
  Matrix.of fun i j => _root_.Sum.elim (P.C i) (P.R i) j

def leftStrip := P.C.submatrix id (atLine σ)

def rightStrip := P.sheet.submatrix (atLine σ) id

def factor := P.leftStrip σ * S

theorem moved_sheet :
    (P.moved (insert σ S)).sheet = P.sheet + P.factor σ S * P.rightStrip σ := by
  ext i j
  cases j with
  | inl q =>
    change advance P.C (insert σ S) i q = P.C i q + _
    rw [advance,inserted_product,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  | inr q =>
    change moveR P.C (insert σ S) P.R i q = P.R i q + _
    rw [moveR,inserted_product,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    rfl

theorem leftStrip_moved :
    (P.moved (insert σ S)).leftStrip σ = P.leftStrip σ + P.factor σ S * subB σ P.C := by
  ext i j
  change advance P.C (insert σ S) i (atLine σ j) = _
  rw [advance,inserted_product,Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  rfl

theorem rightStrip_moved :
    (P.moved (insert σ S)).rightStrip σ =
      P.rightStrip σ + (subB σ P.C * S) * P.rightStrip σ := by
  rw [rightStrip,moved_sheet]
  rfl

theorem read_moved_core (i j : Line m) :
    (P.moved (insert σ S)).read (.core i j) =
      P.read (.core i j) + (P.factor σ S * P.rightStrip σ) i (.inl j) :=
  congrArg (fun A => A i (.inl j)) (P.moved_sheet σ S)

theorem read_moved_terminal (i : Line m) (j : J) :
    (P.moved (insert σ S)).read (.terminal i j) =
      P.read (.terminal i j) + (P.factor σ S * P.rightStrip σ) i (.inr j) :=
  congrArg (fun A => A i (.inr j)) (P.moved_sheet σ S)

theorem moved_compose (U W : Mid m K) : (P.moved U).moved W =
    P.moved (U + (W + U*P.C*W + W*P.C*U + U*P.C*W*P.C*U)) := by
  simp only [moved,moveR,advance,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  congr 1 <;> abel

theorem patch_off {σ : Fin s ↪ Fin m} {x : Fin m → K} {y : Fin s → K}
    {i : Fin m} (hi : i ∉ Set.range σ) : patch x σ y i = x i := by
  rw [patch,Pi.add_apply]
  have he : Bundle.extend σ (y-x ∘ σ) i = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    exact ite_eq_right (fun h => hi ⟨j,h⟩)
  rw [he,add_zero]

theorem extend_site (σ : Fin s ↪ Fin m) (y : Fin s → K) (i : Fin s) :
    Bundle.extend σ y (σ i) = y i := by
  simp [Bundle.extend,σ.injective.eq_iff]

theorem patch_site (σ : Fin s ↪ Fin m) (x : Fin m → K) (y : Fin s → K) (i : Fin s) :
    patch x σ y (σ i) = y i := by
  rw [patch,Pi.add_apply,extend_site,Pi.sub_apply,Function.comp_apply,add_sub_cancel]

theorem patch_again {σ : Fin s ↪ Fin m} {x y : Fin m → K}
    (h : ∀ i, i ∉ Set.range σ → x i = y i) :
    patch x σ (y ∘ σ) = y := by
  ext i
  by_cases hi : i ∈ Set.range σ
  · obtain ⟨j,rfl⟩ := hi
    rw [patch_site,Function.comp_apply]
  · rw [patch_off hi,h i hi]

end Rank2.Forest.Circuit.Palette
