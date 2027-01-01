import FastLDMI.Rise.Raise

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Rise
open Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h i j k : V}
  {P R : Rep V K} {A : Matrix V V K} {x y : H V → K} {f r : V → K} {q : V → ℤ}
  {J : Finset V} {T S : Table V K} {b : ℤ}

open Arbor
variable {W : Type} [Fintype W] [DecidableEq W]
  {F G : Input V K} {C : V → Prop} {e : W → V} {L M N : Matrix V V K}
  {B : Bed V K} {U D : Store V K} {s t : V → ℤ}

variable {l : ℤ} {z : W} {g : V → K} {p : V → ℤ}

/-- Lower and upper displacements of a price filtration. The basis
matrices are logical witnesses. -/
structure Bounds (e : W → V) (q s : V → ℤ) (L M : Matrix V V K) (l b : ℤ) : Prop where
  down : Respects (q ∘ e) (fun i => s (e i) + l) (bridge M L e)
  up : Respects (s ∘ e) (fun i => q (e i) + b) (bridge L M e)

namespace Bounds
variable {d a : ℤ}

theorem refl (u : IsUnit (L.submatrix e e).det) (q : V → ℤ) (p : 0 ≤ l) (c : 0 ≤ b) :
    Bounds e q q L L l b := by
  have y : bridge L L e = 1 := mul_nonsing_inv _ u
  constructor <;> rw [y] <;> intro i j h <;>
    have f := Respects.one (q ∘ e) h <;> simp only [Function.comp_apply] at f ⊢ <;> omega

theorem mono (t : Bounds e q s L M l b) (h : l ≤ d) (g : b ≤ a) :
    Bounds e q s L M d a :=
  ⟨fun _ _ n => (t.down n).trans (add_le_add_right h _),
   fun _ _ n => (t.up n).trans (add_le_add_right g _)⟩

theorem compose (t : Bounds e q s L M l b) (v : Bounds e s p M N d a)
    (u : IsUnit (M.submatrix e e).det) : Bounds e q p L N (l+d) (b+a) := by
  constructor <;> rw [← bridge_comp u]
  · apply t.down.mul
    intro i j n
    have y : s (e i) ≤ p (e j) + d := v.down n
    dsimp only; omega
  · apply v.up.mul
    intro i j n
    have y : s (e i) ≤ q (e j) + b := t.up n
    dsimp only; omega

theorem near (t : Bounds e q s L M l b) (h : l ≤ b)
    (u : IsUnit (L.submatrix e e).det) (v : IsUnit (M.submatrix e e).det) :
    Stability.Near (s ∘ e) (q ∘ e) b (bridge L M e) := by
  refine ⟨bridge_unit u v,t.up,?_⟩
  rw [bridge_inv u]
  exact (t.mono h le_rfl).down

theorem above (t : Bounds e q s L M 0 b) :
    Respects (q ∘ e) (s ∘ e) (bridge M L e) := by simpa using t.down

end Bounds

theorem basis_bounds (v : Span C e) (y : e z = h) (d : Branch F C h q L l g B M) :
    Bounds e B.q B.q M L 0 0 := by
  have u := (d.row v y).compatible
  have w : bridge M L e = fan z (g ∘ e) := by
    rw [bridge,d.map v z y,Matrix.mul_assoc,mul_nonsing_inv _ (d.low.unit v),Matrix.mul_one]
  have r : bridge L M e = (fan z (g ∘ e))⁻¹ := by
    rw [← w,bridge_inv (d.low.unit v)]
  constructor
  · rw [r]; simpa using u.inv.filt
  rw [w]; simpa using u.filt


end
end FastLDMI.Rise
