import NR15.Mouth.Marks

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

namespace Marks
variable (z : Marks p a g χ π h x)
include z

def tracePrice (a : Deck F n) (π : Fin n → ℤ) (h : Fin n) (c : Fin n → ℕ) (t : ℕ) : Grid ℤ :=
  fun k i => reads a π h c (t-k) (tag h i)

theorem loose : Shear.Loose x (tracePrice a π h (cut p a g) (Shear.len x)) := by
  have q (k) (e : k < Shear.len x) : Shear.len x - k = slot (Shear.len x) k + 1 := by
    unfold slot;omega
  constructor
  · intro k e i l m
    let j : Fin n := ⟨i,l.trans_le z.rows.1⟩
    have w : tag h i = j := tag_fin h j
    rw [tracePrice,tracePrice,q k e,w]
    refine (z.scope.steady z.chief ?_).symm
    intro u y
    exact m ((z.pin k e j u (by unfold slot;rw [y];exact l)).trans (congrArg Fin.val y))
  intro k e i l m
  let j : Fin n := ⟨i,l.trans_le z.rows.1⟩
  have w : tag h i = j := tag_fin h j
  have b₀ := z.active (i:=j) e l m
  rw [z.interval _ e,tracePrice,q k e,w]
  exact ⟨b₀.1.trans_le (z.chief _),(z.scope.exact_key z.chief z.bright b₀.1 b₀.2.1).symm⟩

theorem fits (u₁ : Bound a π h (cut p a g h) D) (l : 0 < Shear.limit x)
    (v : Shear.len x ≤ Shear.limit x)
    (w : min (Shear.cols x) (Shear.size x) ≤ Shear.limit x * Shear.limit x)
    (m : Shear.cols x ≤ N) (y : Shear.size x ≤ N) :
    Shear.Fits x N 4 D :=
  ⟨z.regular,⟨_,z.loose⟩,z.depth u₁,l,v,w,m,y⟩

end Marks


end NR15.Mouth
