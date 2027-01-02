import NR15.Mouth.Rates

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

def slot (t k : ℕ) := t-(k+1)

def focus (a : Deck F n) (π : Fin n → ℤ) (h : Fin n) (u : ℕ) (q : ℤ) :=
  (range u).filter fun d => key a π h d = q

def Bound (a : Deck F n) (π : Fin n → ℤ) (h : Fin n) (u D : ℕ) :=
  ∀ q, #(focus a π h u q) ≤ 4+D

structure Marks (p : Scale) (a : Deck F n) (g : Fin n → ℕ) (χ : Fin n → Bool)
    (π : Fin n → ℤ) (h : Fin n) (x : Shear.Chart F) : Prop where
  scope : Scope p a χ g (Shear.len x)
  rows : FitsRows χ (Shear.size x)
  chief : Chief p a g h
  bright : Bright a π χ g
  right : ∀ k < Shear.len x, Shear.tip x k < Shear.size x
  pin : ∀ k < Shear.len x, ∀ i : Fin n, slot (Shear.len x) k < cut p a g i →
    (tip a (slot (Shear.len x) k) i).val < Shear.size x →
      Shear.tip x k = (tip a (slot (Shear.len x) k) i).val
  entry : ∀ k < Shear.len x, ∀ i : Fin n, i.val < Shear.size x →
    Shear.coef x i.val k = if slot (Shear.len x) k < cut p a g i then
      -coeff a (slot (Shear.len x) k) i else 0
  interval : ∀ k < Shear.len x, ∀ q : ℤ, Shear.hit (Shear.bands x k) q ↔
    slot (Shear.len x) k < cut p a g h ∧ key a π h (slot (Shear.len x) k) = q

namespace Marks
variable (z : Marks p a g χ π h x)
include z

theorem active (s : k < Shear.len x) (u₁ : i.val < Shear.size x)
    (v₁ : Shear.coef x i.val k ≠ 0) :
    let d := slot (Shear.len x) k
    d < cut p a g i ∧ coeff a d i ≠ 0 ∧ (tip a d i).val < Shear.size x ∧
      Shear.tip x k = (tip a d i).val := by
  rw [z.entry _ s _ u₁] at v₁
  split at v₁
  next g₀ =>
    have c₀ := neg_ne_zero.mp v₁
    have l := g₀.trans_le ((bounded ..).trans (z.scope.frame.short _))
    have m := z.rows.at_tip z.scope.table u₁ l c₀
    exact ⟨g₀,c₀,m,z.pin k s i g₀ m⟩
  exact (v₁ rfl).elim

theorem regular : Shear.Regular x := by
  refine ⟨z.right,?_⟩
  intro k e
  let i : Fin n := ⟨_,(z.right k e).trans_le z.rows.1⟩
  by_contra y
  obtain ⟨l,m,_,u⟩ := z.active (i:=i) e (z.right k e) y
  have v := l.trans_le ((bounded ..).trans (z.scope.frame.short _))
  apply m
  simpa only [show tip a (slot (Shear.len x) k) i = i from Fin.ext u.symm] using
    z.scope.table.pinned i _ v

theorem depth (u₁ : Bound a π h (cut p a g h) D) (q : ℤ) :
    #(Shear.load x q) ≤ 4+D := by
  refine le_trans (card_le_card_of_injOn (slot (Shear.len x)) ?_ ?_) (u₁ q)
  · intro k l
    have m := Windows.mem_group.mp l
    exact mem_filter.mpr ⟨mem_range.mpr ((z.interval k m.1 q).mp m.2).1,
      ((z.interval k m.1 q).mp m.2).2⟩
  intro k u l b e
  have w := (Windows.mem_group.mp u).1
  have y := (Windows.mem_group.mp b).1
  unfold slot at e
  omega
end Marks


end NR15.Mouth
