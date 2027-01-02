import NR15.Laurel.Ballot
import NR15.Laurel.Price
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

open NR53.Replace.Adaptive

theorem nonzero (r : Run x y σ) (d : k < x.count)
    (u : ∀ i : Fin n, trial σ k i.val = c * x.vectors k i.val) :
    x.vectors k (pivot n y k).val ≠ 0 := by
  intro g
  have w := (r.fresh k d).one
  rw [r.ballot d,Replace.ratio,u,g,mul_zero] at w
  simp at w

theorem value (r : Run x y σ) (d : k < x.count)
    (w : ∀ i ∈ arm n x k, σ.charge k i = x.price n k i)
    (e : x.price n k (pivot n y k) = x.price n k (pivot n x k))
    (u : ∀ i : Fin n, trial σ k i.val = c * x.vectors k i.val)
    (g : Narrow x n k) (i : Fin n) (m : i ∈ arm n x k) :
    y.vectors k i.val = c * x.vectors k i.val / (c * x.vectors k (pivot n y k).val) := by
  rw [r.ballot d,Replace.ratio,u,u]
  by_cases l : x.vectors k i.val = 0
  · simp [l]
  apply ite_eq_left
  have a := (r.fresh k d).inside
  rw [r.group k d] at a
  have j (i : Fin n) : (plan σ.arg k).2.1 i.val = σ.charge k i := by
    rw [Session.charge,r.axes]
    rfl
  have t : (plan σ.arg k).2.2.2.1 = (x.flags k).2.2.2.1 :=
    (r.span k d).trans (r.time k d)
  have b := (r.laws k d).ge i l
  have v := g _ (r.laws k d).pin _ m l
  simp [Replace.window,j,w i m,w _ a,t,e,b,v]


end NR15.Laurel
