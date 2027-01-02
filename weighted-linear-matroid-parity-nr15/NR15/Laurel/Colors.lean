import NR15.Laurel.Hue
import NR15.Laurel.Ballot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

theorem Run.color (r : Run x y σ) (f : (Refill.tag x n).Feed Δ π H σ)
    (d : k < x.count) (h : ∀ i : Fin n, Selected x n k i → i ∉ Δ)
    (a : Paint x s) (b : Paint y s) : s (pivot n y k) = s (pivot n x k) := by
  have v : Hue s (s (pivot n x k)) (orig n x k) := by
    intro i e;rw [entry d] at e
    exact a k d i e
  have l := v.moved d.le r.laws a
  obtain ⟨c,_,g⟩ := silent f d h
  have u : Hue s (s (pivot n x k)) (Replace.Adaptive.data σ.arg k) := by
    intro i e
    have w := g i
    rw [Session.input,r.axes,appeal d] at w
    rw [w] at e
    split at e
    · exact l _ (mul_ne_zero_iff.mp e).2
    exact (e rfl).elim
  apply u.inverse d.le r b (pivot n y k)
  intro m
  have y₀ := (r.fresh k d).one
  change trial σ k (pivot n y k).val = 0 at m
  rw [r.ballot d,Replace.ratio,m] at y₀
  simp at y₀


end NR15.Laurel
