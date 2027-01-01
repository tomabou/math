import FastLDMI.Drift.Level

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}


theorem lack (w : Heavy.Problem s B f h q a) (z₁ : First (F s B h f) R)
    (v : s.hub y = h) (j : used s B f g y l) (e : l < R) :
    ∃ b c, b+c ≤ l ∧ P s B h f y b ∧ G s B h g c := by
  rcases (law (w:=w) v g l).left j with ⟨u,t,k,x,_⟩|b
  · have := z₁.least x;omega
  exact b

namespace Level
variable {m₀ : Level s B h f i R b c}
include w z₁ m₀

/-- A probe before this position can be adjusted in the one free
input so as to silence this arm, leaving its hub profile unchanged. -/
theorem ahead (v : s.hub y = h) (d : used s B f g y l)
    (x : ∃ u, quiet s B f i u ∧ G s B h g = G s B h u) : c ≤ l := by
  by_contra! e
  obtain ⟨u,g',t⟩ := x
  obtain ⟨j,r,k,_,y⟩ := lack w z₁ v d (e.trans_le (by have := m₀.sum;omega))
  rw [t] at y
  have := (lower (m₀:=m₀) (w:=w) (z₁:=z₁) g' y).1
  omega

theorem behind (v : s.hub y = h) (d : used s B f g y l)
    (f₀ : ∃ u, G s B h u c ∧ quiet s B f y u) : b ≤ l := by
  by_contra! e
  have u₀ := m₀.sum
  obtain ⟨u,j,x⟩ := f₀
  obtain ⟨r,t,k,z,_⟩ := lack w z₁ v d (e.trans_le (by omega))
  have := (bounded (w:=w) (z₁:=z₁) v x z j).1
  omega

theorem increase (v : ∃ x, G s B h x c' ∧ quiet s B f i x ∧ x i = 0) : c < c' := by
  obtain ⟨u,t,g⟩ := v
  have v₀ := lower (m₀:=m₀) (w:=w) (z₁:=z₁) g.1 t
  exact lt_of_le_of_ne v₀.1 (fun k => v₀.2 k.symm g.2)

end Level


end
end FastLDMI.Drift
