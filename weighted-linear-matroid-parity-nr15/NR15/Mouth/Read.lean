import NR15.Mouth.Ready

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}


def GridAt (A : Grid F) (u b : ℕ) (X : ℕ → Fin n → F) (a : Deck F n)
    (c : Fin n → ℕ) :=
  ∀ i : Fin n, i.val < u → ∀ j < b, A i.val j = lower a (X j) (c i) i

def Lists (A : Grid F) (u b : ℕ) (X : ℕ → Fin n → F) :=
  ∀ i : Fin n, i.val < u → ∀ j < b, A i.val j = X j i

theorem read_zero (a : Deck F n) :
    GridAt A u b X a (fun _ => 0) ↔ Lists A u b X := Iff.rfl

theorem reduce_row (w : Aligned a) (e : d < high a i) (y : Fin n → F) :
    lower a y (d+1) i + -coeff a d i * lower a y (d+1) (tip a d i) = lower a y d i := by
  simp only [lower,w.pinned i d e,zero_mul,add_zero,neg_mul,add_neg_cancel_right]

theorem skip (z : GridAt A u b X a (fun i => min (d+1) (g i)))
    (e : i.val < u) (l : j₀ < b)
    (w : d < g i → coeff a d i = 0) :
    A i.val j₀ = lower a (X j₀) (min d (g i)) i := by
  rw [z _ e _ l];dsimp only
  by_cases q : d < g i
  · rw [min_eq_left q,min_eq_left q.le];simp only [lower,w q,zero_mul,add_zero]
  rw [min_eq_right (by omega),min_eq_right (by omega)]

theorem Marks.single (z : Marks p a g χ π h x) (m : k < Shear.len x)
    (e : GridAt A (Shear.size x) (Shear.cols x) X a
      (fun i => min (slot (Shear.len x) k + 1) (cut p a g i))) :
    GridAt (Shear.move x k A) (Shear.size x) (Shear.cols x) X a
      (fun i => min (slot (Shear.len x) k) (cut p a g i)) := by
  intro i u₀ j v₀
  rw [Shear.move]
  by_cases w : Shear.coef x i.val k = 0
  · rw [w,zero_mul,add_zero]
    refine skip e u₀ v₀ (fun b₀ => ?_)
    rw [z.entry _ m _ u₀,ite_eq_left b₀] at w
    exact neg_eq_zero.mp w
  obtain ⟨f,_,l,r⟩ := z.active m u₀ w
  have f₁ := f.trans_le (bounded ..)
  have q := (z.scope.pivot f₁).2.mpr f
  rw [r,e _ l _ v₀,e _ u₀ _ v₀,z.entry k m i u₀,ite_eq_left f];dsimp only;rw [min_eq_left f,
    min_eq_left q,min_eq_left f.le]
  exact reduce_row z.scope.table.toAligned (f₁.trans_le (z.scope.frame.short i)) _


end NR15.Mouth
