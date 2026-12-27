import WLMI.Height.Projection

/-!
# Keeping both low-rank factors bounded

For the paired columns D and factors X, Y we track [D | X] and [Y | I].
Retaining the left factor in the first invariant is essential. A small
product alone would give no control on the separate factors.
-/
noncomputable section
namespace WLMI.Height
open Finset Function Matrix WLMI.Flag

variable {K ι κ α β γ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  {g : Gauge K} {b b' l : ℕ}

/-- Horizontal concatenation including auxiliary columns. -/
def side (A : Matrix ι α K) (X : Matrix ι β K) : Matrix ι (α ⊕ β) K :=
  Matrix.of fun i => Sum.elim (A i) (X i)

variable {A : Matrix ι α K} {X : Matrix ι κ K}

/-- The upper-triangular test on both panels suffices to filter them jointly. -/
theorem Frame.panels (h : Frame g (side A X) b) {s : ι → ℝ} {p : α → ℝ} {w : κ → ℝ}
    (ha : Upper A s p) (hx : Upper X s w) :
    Frame g (side (Flag.cut A s p) (Flag.cut X s w)) b := by
  have hu : Upper (side A X) s (Sum.elim p w) := by
    rintro i (j|k)
    · exact ha i j
    · exact hx i k
  have he : Flag.cut (side A X) s (Sum.elim p w) =
      side (Flag.cut A s p) (Flag.cut X s w) := by
    ext i j; cases j <;> rfl
  rw [← he]
  exact h.cut hu

/-- The same invertible row change is applied to the original columns and X. -/
theorem Frame.panelRow (h : Frame g (side A X) b) {P : Matrix ι ι K} (hp : P.det ≠ 0) :
    Frame g (side (P*A) (P*X)) b := by
  have he : side (P*A) (P*X) = P * side A X := by ext i j; cases j <;> rfl
  rw [he]
  exact h.row hp

/-- Recover the right factor from its appended identity. -/
theorem Frame.withId {A : Matrix ι α K} (h : Frame g (side A (1 : Matrix ι ι K)) b) :
    Table g A b := by
  exact (h.normal (f:=Sum.inr) rfl).select Sum.inl

variable [Fintype κ] [DecidableEq κ]
  {Y : Matrix κ β K} {N : Matrix κ κ K} {r : β → α} {f : κ → β ⊕ κ}
  {s : ι → ℝ} {p : α → ℝ} {w : κ → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- A column of XN is either a red column of D or an existing auxiliary column. -/
private theorem pickedLeft (hr : ∀ i j, (X*Y) i j = A i (r j))
    (hf : cols (side Y 1) f = N) (i : ι) (j : κ) :
    (X*N) i j = side A X i (Sum.map r id (f j)) := by
  rw [← hf,mul_apply]
  simp only [cols_apply]
  cases he : f j with
  | inl k => exact hr i k
  | inr k =>
    change (X * (1 : Matrix κ κ K)) i k = X i k
    rw [Matrix.mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- The selected column prices are the prices on the red columns, padded by zeros. -/
theorem leftUpper (hr : ∀ i j, (X*Y) i j = A i (r j))
    (hf : cols (side Y 1) f = N) (hs : ∀ i, 0 ≤ s i)
    (hw : ∀ j, w j = Sum.elim (p ∘ r) (fun _ => 0) (f j)) (ha : Upper A s p) :
    Upper (X*N) s w := by
  intro i j hne
  rw [pickedLeft hr hf] at hne
  rw [hw]
  cases he : f j with
  | inl k =>
    rw [he] at hne
    exact ha i (r k) hne
  | inr k => exact hs i

/-- The right panel is normalized by N, then trimmed together with its identity. -/
theorem Frame.adapt (h : Frame g (side Y (1 : Matrix κ κ K)) b)
    (hf : cols (side Y 1) f = N) (hn : N.det ≠ 0) {q : β → ℝ}
    (hy : Upper (N⁻¹ * Y) w q) :
    Frame g (side (Flag.cut (N⁻¹ * Y) w q) (1 : Matrix κ κ K)) b := by
  let e : β ⊕ κ → β ⊕ κ := Sum.elim Sum.inl f
  have he : (side Y (1 : Matrix κ κ K)).submatrix id e = side Y N := by
    rw [← hf]; ext i j; cases j <;> rfl
  have h₁ := h.select e
  rw [he] at h₁
  have hd : N⁻¹.det ≠ 0 := by rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hn
  have h₂ := h₁.panelRow hd
  rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)] at h₂
  have hi : Upper (1 : Matrix κ κ K) w w := by
    intro i j hne
    by_cases heq : i = j
    · exact heq ▸ le_rfl
    · exact False.elim (hne (by simp [heq]))
  have h₃ := h₂.panels hy hi
  have hh : Flag.cut (1 : Matrix κ κ K) w w = 1 := by
    ext i j; by_cases hh : i = j <;> simp [Matrix.one_apply,hh]
  rwa [hh] at h₃

/-- One factored trim. No multiplier on either old height is introduced. -/
theorem Frame.factors (h : Frame g (side A X) b)
    (hY : Frame g (side Y (1 : Matrix κ κ K)) b')
    (hr : ∀ i j, (X*Y) i j = A i (r j))
    (hf : cols (side Y 1) f = N) (hn : N.det ≠ 0)
    (ha : Upper A s p) (hx : Upper (X*N) s w)
    (hy : Upper (N⁻¹*Y) w (p ∘ r)) :
    Frame g (side (Flag.cut A s p) (Flag.cut (X*N) s w)) b ∧
    Frame g (side (Flag.cut (N⁻¹*Y) w (p ∘ r)) (1 : Matrix κ κ K)) b' := by
  let e : α ⊕ κ → α ⊕ κ := Sum.elim Sum.inl (Sum.map r id ∘ f)
  have he : (side A X).submatrix id e = side A (X*N) := by
    ext i j
    cases j with
    | inl k => rfl
    | inr k => exact (pickedLeft hr hf i k).symm
  have h₁ := h.select e
  rw [he] at h₁
  exact ⟨h₁.panels ha hx,hY.adapt hf hn hy⟩

end WLMI.Height
end
