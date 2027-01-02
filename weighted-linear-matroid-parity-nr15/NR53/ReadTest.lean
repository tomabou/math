import NR53.Spread

/-! Specialize to two external coordinates. The result can be
transported along an embedding of fields using determinants. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I U H V : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U}

def pins : Bool → Option (Option I)
  | false => some none
  | true => none

def wrap : Option (Option V) ≃ V ⊕ Bool where
  toFun
    | none => .inr true
    | some none => .inr false
    | some (some x) => .inl x
  invFun
    | .inr true => none
    | .inr false => some none
    | .inl x => some (some x)
  left_inv := by rintro (_|_|_) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem pin_test (A : Matrix I I F) (c z : I → F) (a : F) :
    Regular ((border (border A c) (cons a z)).submatrix pins pins) ↔ a ≠ 0 := by
  constructor
  · intro h e
    subst a
    have q := h (fun _ => 1) (by
      ext (_|_) <;> simp [mulVec,dotProduct,pins,border,cons])
    exact one_ne_zero (congrFun q true)
  · intro e v p
    have l := congrFun p true
    have r := congrFun p false
    simp [mulVec,dotProduct,pins,border,cons,e] at l r
    ext (_|_)
    · exact l
    · exact r

namespace Hubs
variable (R : Hubs D H) (z : I → F)

def success (T : Finset U) :=
  Test (D.B.submatrix (R.port T) (R.port T)) (D.c ∘ R.port T) (z ∘ R.port T) 0

theorem display_init :
    D.display z 0 = border (border D.B D.c) (cons 0 z) := by
  simp [Family.display,Family.L,Family.part,readout,y,w,P,M]

theorem displays_pins (T : Finset U) :
    R.displays z T pins ↔ R.success z T := by
  unfold displays
  rw [display_init]
  let g := push (some none) none (old ∘ R.port T)
  rw [relabel _ _ g wrap (by rintro (_|_|_) <;> rfl)]
  have u : ((border (border D.B D.c) (cons 0 z)).submatrix g g) =
      border (border (D.B.submatrix (R.port T) (R.port T)) (D.c ∘ R.port T))
        (cons 0 (z ∘ R.port T)) := by
    ext (_|_|_) (_|_|_) <;> rfl
  rw [u]; rfl

theorem observes (S : Finset U) [Infinite F] :
    (∃ t, (∀ i, i ∉ S → t i = 0) ∧ D.Firm t ∧ z ⬝ᵥ D.out t ≠ 0) ↔
      ∃ T ⊆ S, R.success z T := by
  simp only [← displays_pins,← spread,Family.Exposed,Family.display,readout,pin_test,
    neg_ne_zero,Family.out]

theorem annihilator [Infinite F] :
    D.Annihilates z ↔ ∀ T, ¬R.success z T := by
  have e := R.observes z univ
  simp only [mem_univ,not_true_eq_false,false_implies,implies_true,true_and,subset_univ] at e
  simpa [Family.Annihilates] using not_congr e

end Hubs
end NR53.Skew
