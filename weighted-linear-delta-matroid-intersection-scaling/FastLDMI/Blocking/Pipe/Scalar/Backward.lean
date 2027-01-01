import FastLDMI.Blocking.Pipe.Scalar.DeployScreen

/-! Transfer an upper cursor through a backward row change. For each surviving nonzero it suffices to have one no-earlier predecessor from the previous screen. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {M₁ : Table N K} {k₀ : Keys n}

def Backward (M M₁ : Table N K) (R T : Finset (Fin N)) (j : Fin N) :=
  ∀ i ∈ T, M₁ j i ≠ 0 → ∃ k ∈ R, i ≤ k ∧ M j k ≠ 0

theorem same_block (v : l.block i' = lane) : l.site lane (l.index i') = i' := by
  subst lane;exact l.site_pair i'

theorem back_home (a : PathSet M P S R) (m : l.site lane col ∈ P \ S)
    (h : Backward M M₁ R T (l.site lane col))
    (t : home l M₁ T lane col row) : ∃ j, home l M R lane col j ∧ row ≤ j := by
  obtain ⟨i,q,e,y⟩ := h _ t.1 t.2
  have z := l.earlier (a.2.2.2 _ m i q y)
  have u : l.block (l.site lane row) ≤ l.block i := Nat.div_le_div_right (Fin.le_def.mp e)
  rw [l.block_site] at u z
  have k := same_block (le_antisymm z u)
  refine ⟨l.index i,?_,?_⟩
  · rw [home,k];exact ⟨q,y⟩
  rw [← k] at e
  exact Fin.le_def.mpr (Nat.le_of_add_le_add_left (Fin.le_def.mp e))

theorem Ceiling.transfer (a : PathSet M P S R) (m : l.site lane col ∈ P \ S)
    (h : Backward M M₁ R T (l.site lane col))
    (c : Ceiling l M R lane width k₀ col) : Ceiling l M₁ T lane width k₀ col := by
  constructor
  · intro row d
    obtain ⟨j,e,g⟩ := back_home a m h d
    exact lt_of_le_of_lt g (c.inside _ e)
  intro y i d
  obtain ⟨j,e,g,t⟩ := h _ d.1 d.2.2
  have z := l.earlier (a.2.2.2 _ m j e t)
  rw [l.block_site] at z
  rcases z.eq_or_lt with r|r
  · have b : home l M R lane col (l.index j) := by
      rw [home,same_block r];exact ⟨e,t⟩
    have := c.inside _ b
    omega
  have b := c.outside y j ⟨e,r,t⟩
  exact lt_of_le_of_lt (Nat.div_le_div_right (Fin.le_def.mp g)) b

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
