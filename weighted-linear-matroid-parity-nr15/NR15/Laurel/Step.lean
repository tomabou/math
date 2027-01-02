import NR15.Laurel.Window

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

theorem step (r : Run x y σ) (f : (Refill.tag x n).Feed Δ π H σ)
    (d : k < x.count) (h : Tracks n x y (arm n x k) k)
    (u : ∀ i : Fin n, Selected x n k i → i ∉ Δ)
    (w : ∀ i ∈ arm n x k, σ.charge 0 i = y.table.2 i.val ∧ x.table.2 i.val = y.table.2 i.val)
    (g : Wins x n k ∧ Narrow x n k) : Same n x y k := by
  have a := r.laws k d
  have b := r.fresh k d
  have z := b.inside
  rw [r.group k d] at z
  have m := r.sync d.le h (fun i t => (w i t).2)
  have v (i) (s : i ∈ arm n x k) : x.price n k i = y.price n k i := m.price _ s
  have p (i) (s : i ∈ arm n x k) : σ.charge k i = x.price n k i :=
    (r.worth d.le (w i s).1).trans (v i s).symm
  have t := (unpaid f d u).symm.trans (r.target k d)
  have e : x.price n k (pivot n y k) = x.price n k (pivot n x k) := by
    rw [v _ z,b.base,a.base,t]
  obtain ⟨c,q,j⟩ := scalar r f d h u
  have nz := nonzero r d j
  have l := value r d p e j g.2
  have B := (m.high z a.inside).mp (g.1 _ a.pin _ z e nz)
  have g₀ : Selected y n k (pivot n x k) := by
    change pivot n x k ∈ arm n y k
    rw [r.group k d]
    exact a.inside
  have g₁ : y.price n k (pivot n x k) = y.price n k (pivot n y k) := by
    rw [← v _ a.inside,← v _ z,e]
  have g₂ : y.vectors k (pivot n x k).val ≠ 0 := by
    rw [l _ a.inside,a.one,mul_one]
    exact div_ne_zero q (mul_ne_zero q nz)
  have D : Vote.High y k (pivot n x k) (pivot n y k) :=
    r.tier.wins k (d.trans_eq r.count) _ b.pin _ g₀ g₁ g₂
  have E : pivot n x k = pivot n y k :=
    Vote.High.antisymm r.tier (d.trans_eq r.count).le D B
  refine ⟨a.pin.trans ((congrArg Fin.val E).trans b.pin.symm),fun i => ?_,t⟩
  by_cases w₀ : i ∈ arm n x k
  · rw [l i w₀,← E,a.one,mul_one,mul_comm c, mul_div_cancel_right₀ _ q]
  rw [a.off i w₀,b.off i (by rw [r.group k d]; exact w₀)]


end NR15.Laurel
