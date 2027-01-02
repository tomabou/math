import NR53.DelayedAppend
import NR53.DelayedMerged
import NR53.Constellation

/-! Every direction met by the candidate is in the same true component. This also holds for the cell retained on ties. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x z : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

namespace Frame
variable (b : Frame E M L σ)
include b

theorem collision_with (p : R.permits M i) (s : ¬Pressure D R M L σ i)
    (c : ¬L.used i) (f : Fresh L σ n)
    (e : (L.add i (R.ray M i)).sees D i j) :
    E.full (R.ofAxis i) ∧ E.together (R.ofAxis j) (R.ofAxis i) := by
  let G := L.add i (R.ray M i)
  have v : G.used i := Or.inl rfl
  have a := b.book_next p s c f
  have r := (b.post p c f).2.2.1
  have h := E.collision (r _ e.1) (a.space _ e.1) (r _ v) (a.space _ v) e.2
  exact ⟨(E.same h.2).mp h.1,h.2⟩

theorem partner (p : R.permits M i) (s : ¬Pressure D R M L σ i)
    (c : ¬L.used i) (f : Fresh L σ n)
    (v : hit M (R.collect M (L.add i (R.ray M i)) i) l) :
    (M l).live ∧ E.together l (R.ofAxis i) := by
  rcases v with u|⟨j,w,h⟩
  · have d : M l = M (R.ofAxis i) := b.pin_eq u
    exact ⟨d.symm ▸ p.1,b.same d⟩
  · have d : M l = M (R.ofAxis j) := b.pin_eq h
    have m := b.collision_with p s c f w
    exact ⟨d.symm ▸ ((b.post p c f).1 _ w.1).1,E.eqv.trans (b.same d) m.2⟩

end Frame
end Delayed
end NR53.Skew.Hubs
