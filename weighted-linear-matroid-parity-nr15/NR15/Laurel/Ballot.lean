import NR15.Laurel.Cancel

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

def trial (σ : Spin.Session F (Fin n)) (k : ℕ) :=
  σ.inverseAt k (data σ.arg k)

theorem scalar (r : Run x y σ) (f : (Refill.tag x n).Feed Δ π H σ)
    (d : k < x.count) (h : Tracks n x y (arm n x k) k)
    (u : ∀ i : Fin n, Selected x n k i → i ∉ Δ) :
    ∃ c : F, c ≠ 0 ∧ ∀ i : Fin n, trial σ k i.val = c * x.vectors k i.val := by
  obtain ⟨c,g,t⟩ := silent f d u
  obtain ⟨p,w⟩ := cancel r d.le h (proper d (r.laws k d))
  have m : data σ.arg k = c • (Refill.tag x n).product k (orig n x k) := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases e : j < n
    · let i : Fin n := ⟨j,e⟩
      have a := t i
      rw [Session.input,r.axes,appeal d] at a
      rw [show j = i.val from rfl,a]
      split
      · rfl
      next l => rw [p.2 i l,mul_zero]
    rw [p.1 j (le_of_not_gt e),mul_zero]
    simp [data,rectangle,tab,r.dim,r.length,d,e]
  refine ⟨c,g,fun i => ?_⟩
  rw [trial,m,map_smul,Pi.smul_apply,smul_eq_mul,w i,entry d]

theorem Run.ballot (r : Run x y σ) (d : k < x.count) (i : Fin n) :
    y.vectors k i.val =
    Replace.ratio (plan σ.arg k) (trial σ k) (pivot n y k).val i.val := by
  have w := (σ.done.1 k (d.trans_eq r.length.symm)).1
  rw [r.col k d i,← r.here d,Session.address,w]
  let a := Replace.vote σ.arg.1.2.1 (plan σ.arg k) (σ.arg.1.2.2.2 k) (trial σ k)
  change Replace.unit F a i.val - tab (0 : F) σ.arg.1.2.1 (fun j =>
    Replace.unit F a j - Replace.ratio (plan σ.arg k) (trial σ k) a j) i.val = _
  rw [tab_in _ _ (i.isLt.trans_eq r.dim.symm),sub_sub_cancel]
  rfl


end NR15.Laurel
